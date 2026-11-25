# A model value must reach a module only through the program's imports: model-special-methods
# counts as checked, and the PySpec model trusts are left out, for a module that the imports don't
# connect to a model module. The builtins module is a path without an import edge: a stores a
# lib.C under a builtin name, by an assignment or by setattr, or on a builtin function, and b reads
# it. The pass rejects each write, so the import graph sees every path.
import lib
import builtins

builtins.X = lib.C()
