#include <ql/math/distributions/normaldistribution.hpp>
extern "C" double nc_quantlib_inverse(double p) {
    return QuantLib::InverseCumulativeNormal::standard_value(p);
}
