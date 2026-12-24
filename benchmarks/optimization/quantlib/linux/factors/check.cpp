#include <ql/methods/finitedifferences/meshers/uniformgridmesher.hpp>
#include <ql/methods/finitedifferences/operators/triplebandlinearop.hpp>
#include <ql/methods/finitedifferences/operators/fdmlinearoplayout.hpp>
#include <cfenv>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace QuantLib;

class TestOp : public TripleBandLinearOp {
  public:
    TestOp(Size direction, const ext::shared_ptr<FdmMesher>& mesher)
    : TripleBandLinearOp(direction, mesher) {
        for (Size i = 0; i < temp_.size(); ++i) {
            lower_[i] = i % 7 ? -0.12 : 0.0;
            diag_[i] = 2.1 + (i % 17) * 0.001;
            upper_[i] = i % 5 ? 0.13 : 0.0;
        }
    }
    void dump(const Array& rhs, Real a = 0.3, Real b = 1.0) {
        Array result = solve_splitting(rhs, a, b);
        std::fwrite(&result[0], sizeof(Real), result.size(), stdout);
        std::fwrite(&temp_[1], sizeof(Real), result.size()-1, stdout);
    }
    void check() {
        Array rhs(temp_.size(), 0.0);
        for (Size j = 0; j < 6; ++j) {
            for (Size i = 0; i < rhs.size(); ++i)
                rhs[i] = (int((i*13+j*37)%97)-48)*0.01;
            dump(rhs);
        }
        lower_[2] *= 2;
        dump(rhs);
        upper_[3] *= 3;
        dump(rhs);
        diag_[4] *= 2;
        dump(rhs);
        dump(rhs, -0.0);
        dump(rhs, 0.0);
        dump(rhs, 0.3, 1.25);
        std::feclearexcept(FE_ALL_EXCEPT);
        dump(rhs);
        std::fesetround(FE_DOWNWARD);
        dump(rhs);
        std::fesetround(FE_TONEAREST);
        // Pivot failure partway through a miss must invalidate the entry.
        const Size k = direction_ ? reverseIndex_[10] : 10;
        const Real l = lower_[k], d = diag_[k];
        lower_[k] = 0.0;
        diag_[k] = -1.0;
        try {
            dump(rhs, 1.0);
            std::abort();
        } catch (const Error&) {}
        lower_[k] = l;
        diag_[k] = d;
        dump(rhs);
        dump(rhs);
    }
};

int main() {
    for (Size n : {15, 16, 17, 32, 625}) {
        auto layout = ext::make_shared<FdmLinearOpLayout>(std::vector<Size>{32, n});
        auto mesh = ext::make_shared<UniformGridMesher>(
            layout, std::vector<std::pair<Real, Real>>{{0, 1}, {0, 1}});
        for (Size d : {0, 1})
            TestOp(d, mesh).check();
    }
}
