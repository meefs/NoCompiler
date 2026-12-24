#define BOOST_TEST_MODULE QuantLibLinux
#include <boost/test/included/unit_test.hpp>
#include <ql/math/distributions/normaldistribution.hpp>
#include <nc_inverse.h>
#include <cstring>

BOOST_AUTO_TEST_CASE(inverseWrapper) {
    for (double p : {1e-14, 0.024249, 0.02425, 0.13, 0.5, 0.73, 0.97575, 0.975751, 1.0-1e-14}) {
        double expected = QuantLib::InverseCumulativeNormal::standard_value(p);
        double actual = nc_quantlib_inverse(p);
        BOOST_CHECK_EQUAL(std::memcmp(&expected, &actual, sizeof(double)), 0);
    }
}
