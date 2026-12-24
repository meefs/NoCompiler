#include <ql/math/distributions/normaldistribution.hpp>
extern "C" double inverse(double p) {
    return QuantLib::InverseCumulativeNormal::standard_value(p);
}
