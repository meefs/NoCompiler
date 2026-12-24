// Repeat the registered upstream Boost.Test invoker in one native process.
#include <boost/test/unit_test.hpp>

namespace {
void repeat(const char* suite, const char* name, unsigned count) {
    using namespace boost::unit_test;
    auto& root = framework::get<test_suite>(framework::master_test_suite().get("QuantLibTests"));
    auto& cases = framework::get<test_suite>(root.get(suite));
    auto& test = framework::get<test_case>(cases.get(name));
    for (unsigned i = 0; i < count; ++i)
        test.p_test_func.get()();
}
}

BOOST_AUTO_TEST_CASE(profileFdm) {
    repeat("FdmLinearOpTests", "testFdmHestonAmerican", 50);
}
BOOST_AUTO_TEST_CASE(profileMc) {
    repeat("EuropeanOptionTests", "testMcEngines", 10);
}
BOOST_AUTO_TEST_CASE(profileQmc) {
    repeat("EuropeanOptionTests", "testQmcEngines", 100);
}
