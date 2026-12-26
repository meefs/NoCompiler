#include <ql/quantlib.hpp>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using namespace QuantLib;

static void dump(std::ofstream& out, const Array& a) {
    uint64_t n = a.size();
    out.write(reinterpret_cast<const char*>(&n), 8);
    out.write(reinterpret_cast<const char*>(a.begin()), n * sizeof(double));
}

static void dump_vec(std::ofstream& out, const std::vector<uint32_t>& v) {
    uint64_t n = v.size();
    out.write(reinterpret_cast<const char*>(&n), 8);
    out.write(reinterpret_cast<const char*>(v.data()), n * sizeof(uint32_t));
}

// Exposes protected TripleBandLinearOp members to construct the exact aliasing
// counterexample (rhs == temp_) and adversarial boundary inputs (-0.0, Inf, qNaN, sNaN).
struct ExposedTB : public TripleBandLinearOp {
    using TripleBandLinearOp::TripleBandLinearOp;
    Array& expose_temp() { return temp_; }
    Real* expose_lower() { return lower_.get(); }
    Real* expose_diag() { return diag_.get(); }
    Real* expose_upper() { return upper_.get(); }
};

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::ofstream out;
    out.exceptions(std::ios::failbit | std::ios::badbit);
    out.open(argv[1], std::ios::binary);

    // 1. Heston 200x100 full 20,000-point grid + adversarial -0.0, Inf, qNaN, sNaN at boundaries
    {
        std::vector<Size> dims = {200, 100};
        auto layout = ext::make_shared<FdmLinearOpLayout>(dims);
        auto m1 = ext::make_shared<Uniform1dMesher>(std::log(50.0), std::log(200.0), 200);
        auto m2 = ext::make_shared<Uniform1dMesher>(0.01, 0.5, 100);
        auto mesher = ext::make_shared<FdmMesherComposite>(m1, m2);

        ExposedTB op0(0, mesher);
        ExposedTB op1(1, mesher);
        FirstDerivativeOp dx(0, mesher);
        SecondDerivativeOp dxx(0, mesher);
        FirstDerivativeOp dy(1, mesher);
        SecondDerivativeOp dyy(1, mesher);
        NinePointLinearOp dxy = SecondOrderMixedDerivativeOp(0, 1, mesher);

        Array coeff(layout->size());
        Array rhs(layout->size());
        for (Size i = 0; i < layout->size(); ++i) {
            coeff[i] = 0.05 + 0.001 * (i % 19);
            rhs[i] = std::max(0.0, 100.0 - std::exp(mesher->locations(0)[i]));
        }
        op0.axpyb(coeff, dx, dxx.mult(coeff), Array());
        op1.axpyb(coeff, dy, dyy.mult(coeff), Array());

        dump(out, op0.apply(rhs));
        dump(out, op1.apply(rhs));
        dump(out, dxy.apply(rhs));

        op0.expose_temp()[0] = -0.0;
        op1.expose_temp()[0] = -0.0;
        Array s0 = op0.solve_splitting(rhs, -0.02, 1.0);
        Array s1 = op1.solve_splitting(s0, -0.02, 1.0);
        dump(out, s0);
        dump(out, op0.expose_temp());
        dump(out, s1);
        dump(out, op1.expose_temp());

        // Adversarial -0.0 at split boundaries
        Array rhs_nz = rhs;
        rhs_nz[0] = -0.0;
        rhs_nz[5000] = -0.0;
        rhs_nz[10000] = -0.0;
        rhs_nz[15000] = -0.0;
        rhs_nz[1] = -0.0;
        dump(out, op0.solve_splitting(rhs_nz, -0.02, 1.0));
        dump(out, op0.expose_temp());
        dump(out, op1.solve_splitting(rhs_nz, -0.02, 1.0));
        dump(out, op1.expose_temp());

        // Adversarial +Inf at boundary predecessor
        Array rhs_inf = rhs;
        rhs_inf[4999] = std::numeric_limits<double>::infinity();
        dump(out, op0.solve_splitting(rhs_inf, -0.02, 1.0));
        dump(out, op0.expose_temp());
        dump(out, op1.solve_splitting(rhs_inf, -0.02, 1.0));
        dump(out, op1.expose_temp());

        // Adversarial qNaN & sNaN at split boundaries
        Array rhs_qnan = rhs;
        rhs_qnan[9999] = std::numeric_limits<double>::quiet_NaN();
        rhs_qnan[5000] = std::numeric_limits<double>::signaling_NaN();
        dump(out, op0.solve_splitting(rhs_qnan, -0.02, 1.0));
        dump(out, op0.expose_temp());
        dump(out, op1.solve_splitting(rhs_qnan, -0.02, 1.0));
        dump(out, op1.expose_temp());
    }

    // 2. THE EXACT ALIASING COUNTEREXAMPLE: rhs IS temp_ (same Array object)!
    //    Old stateful cache returned 0.0 instead of 1.0 here.
    {
        std::vector<Size> dims = {16, 8};
        auto m1 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 16);
        auto m2 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 8);
        auto mesher = ext::make_shared<FdmMesherComposite>(m1, m2);

        FirstDerivativeOp dx0(0, mesher);
        ExposedTB op0(0, mesher);
        op0.axpyb(Array(), dx0, dx0, Array());
        Array& t0 = op0.expose_temp();
        for (Size i = 0; i < t0.size(); ++i) t0[i] = 1.0 + 0.1 * i;
        Array res_alias0 = op0.solve_splitting(t0, -0.05, 1.0);
        dump(out, res_alias0);
        dump(out, t0);

        ExposedTB op1(1, mesher);
        FirstDerivativeOp dx1(1, mesher);
        op1.axpyb(Array(), dx1, dx1, Array());
        Array& t1 = op1.expose_temp();
        for (Size i = 0; i < t1.size(); ++i) t1[i] = 2.0 + 0.1 * i;
        Array res_alias1 = op1.solve_splitting(t1, -0.05, 1.0);
        dump(out, res_alias1);
        dump(out, t1);
    }

    // 3. Odd grid sizes (7x5 = 35): tests 1-element scalar tails and odd fallback
    {
        auto m1 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 7);
        auto m2 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 5);
        auto mesher = ext::make_shared<FdmMesherComposite>(m1, m2);
        SecondDerivativeOp dxx(0, mesher);
        SecondOrderMixedDerivativeOp dxy(0, 1, mesher);
        Array r(35);
        for (Size i = 0; i < 35; ++i) r[i] = 0.3 * i - 2.0;
        dump(out, dxx.apply(r));
        dump(out, dxy.apply(r));
        dump(out, dxx.mult(r).apply(r));
        dump(out, dxx.solve_splitting(r, -0.01, 1.0));
    }

    // 4. Both directions must throw QuantLib::Error on a zero pivot.
    for (Size direction : {0U, 1U}) {
        auto m1 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 16);
        auto m2 = ext::make_shared<Uniform1dMesher>(0.0, 1.0, 8);
        auto mesher = ext::make_shared<FdmMesherComposite>(m1, m2);
        ExposedTB op0(direction, mesher);
        for (Size i = 0; i < 128; ++i) {
            op0.expose_lower()[i] = 0.0;
            op0.expose_diag()[i] = 1.0;
            op0.expose_upper()[i] = 0.0;
        }
        op0.expose_diag()[70] = 0.0; // zero pivot in lane 2
        Array r(128, 1.0);
        uint64_t threw = 0;
        try {
            (void)op0.solve_splitting(r, 1.0, 0.0);
        } catch (const Error&) {
            threw = 1;
        }
        if (!threw) return 3;
        out.write(reinterpret_cast<const char*>(&threw), 8);
    }

    // 5. SobolRsg: 65,536 draws (1D) + 4,096 draws (12D) across all trailing-ones bit patterns
    {
        SobolRsg s1(1, 0, SobolRsg::JoeKuoD7);
        for (int i = 0; i < 65536; ++i) {
            const auto& v = s1.nextInt32Sequence();
            dump_vec(out, v);
        }
        SobolRsg s12(12, 0, SobolRsg::JoeKuoD7);
        for (int i = 0; i < 4096; ++i) {
            const auto& v = s12.nextInt32Sequence();
            dump_vec(out, v);
        }
    }

    // A late exceptional value exercises fallback after earlier stores.
    // Initialize the scratch sentinel explicitly because temp_[0] is never written.
    for (Size direction : {0U, 1U}) {
        auto mesh = ext::make_shared<FdmMesherComposite>(
            ext::make_shared<Uniform1dMesher>(0.0, 1.0, 16),
            ext::make_shared<Uniform1dMesher>(0.0, 1.0, 8));
        ExposedTB op(direction, mesh);
        Array rhs(128, 1.0);
        for (Size i = 0; i < rhs.size(); ++i) {
            op.expose_lower()[i] = op.expose_upper()[i] = 0.0;
            op.expose_diag()[i] = 1.0;
            op.expose_temp()[i] = 17.0;
        }
        for (double v : {-0.0, std::numeric_limits<double>::infinity(),
                         std::numeric_limits<double>::quiet_NaN(),
                         std::numeric_limits<double>::signaling_NaN()}) {
            rhs[127] = v;
            dump(out, op.solve_splitting(rhs, 1.0, 1.0));
            dump(out, op.expose_temp());
        }
    }
    out.close();
    return 0;
}
