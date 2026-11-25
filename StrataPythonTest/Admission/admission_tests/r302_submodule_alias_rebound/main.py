# CPython 3.12 runs import pkg.sub as s as an import of pkg.sub, then a read of the attribute sub of
# pkg (IMPORT_FROM), so s is what pkg binds to sub, here 5, not the submodule. The pass rejects the
# alias, since pkg may bind sub (unmodelled-member), and a package that binds the name of one of
# its submodules (rebinding).
import pkg.sub as s

print(s)
