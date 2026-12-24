function(quantlib_targets)
    set(wrapper "${CMAKE_CURRENT_FUNCTION_LIST_DIR}/nc_inverse.cpp")
    target_sources(ql_library PRIVATE "${wrapper}")
    set_source_files_properties("${wrapper}" TARGET_DIRECTORY ql_library
        PROPERTIES COMPILE_OPTIONS "-fno-optimize-sibling-calls")
    set_source_files_properties(
        "${wrapper}"
        "${CMAKE_SOURCE_DIR}/ql/math/randomnumbers/sobolrsg.cpp"
        "${CMAKE_SOURCE_DIR}/ql/math/randomnumbers/mt19937uniformrng.cpp"
        "${CMAKE_SOURCE_DIR}/ql/methods/finitedifferences/operators/triplebandlinearop.cpp"
        "${CMAKE_SOURCE_DIR}/ql/methods/finitedifferences/tridiagonaloperator.cpp"
        TARGET_DIRECTORY ql_library PROPERTIES SKIP_UNITY_BUILD_INCLUSION ON)
endfunction()
cmake_language(DEFER CALL quantlib_targets)
