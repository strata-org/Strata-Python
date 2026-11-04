# "import pkg.b as pb" binds pkg's attribute b (IMPORT_FROM), not the submodule: in CPython 3.12,
# pkg binds b = 5 after it imports pkg.b, so "except pb.E" raises AttributeError.
import pkg.b as pb

try:
    raise ValueError("v")
except pb.E:
    pass
except ValueError:
    pass
