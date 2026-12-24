"""Generate an experimental translation unit without editing the QuantLib tree."""
import sys
from pathlib import Path
from textwrap import indent

source, dest = map(Path, sys.argv[1:])
code = (source / "ql/methods/finitedifferences/operators/triplebandlinearop.cpp").read_text()
code = code.replace("namespace QuantLib {", '#include "cache.hpp"\n\nnamespace QuantLib {', 1)
start = code.index("            auto previous = index(0);")
end = code.index("            // j cannot", start)
body = code[start:end]
for lhs, row in [("previous", "0"), ("current", "j")]:
    marker = f"result[{lhs}] ="
    if body.count(marker) != 1:
        raise ValueError("unsupported Thomas solver")
    body = body.replace(marker, f"if (record) cache.beta[{row}] = beta;\n" +
                        (" " * (12 if row == "0" else 16)) + marker)

code = code[:start] + """            static thread_local nc::Factors cache;
            const int status = nc::flags();
            const bool enabled = status >= 0 && size >= 512 && size <= 65536;
            const auto* order = direction_ == 0 ? nullptr : reverseIndex_.get();
            if (enabled && cache.matches(size, status, a, b, lptr, dptr, uptr, order)) {
                std::memcpy(&temp_[1], cache.temp.data(), (size-1)*sizeof(Real));
                auto previous = index(0);
                result[previous] = r[previous]*cache.beta[0];
                for (auto j=1U; j<size; ++j) {
                    const auto current = index(j);
                    result[current] =
                        (r[current] - a*lptr[current]*result[previous]) * cache.beta[j];
                    previous = current;
                }
            } else {
                const bool record = enabled && cache.prepare(size, order != nullptr);
""" + indent(body, "    ") + """                if (record)
                    cache.commit(size, a, b, lptr, dptr, uptr, order, &temp_[1]);
            }

""" + code[end:]
dest.write_text(code)
