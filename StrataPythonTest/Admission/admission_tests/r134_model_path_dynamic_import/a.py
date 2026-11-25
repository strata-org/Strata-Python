# A model value must reach a module only through the program's imports (see
# r132_model_path_builtins). An import by a computed name is a path that the import graph doesn't
# see: a and a2 store a lib.C in the module m through __import__ and importlib, and d, which
# imports m but no model module, reads it back. The pass rejects both imports.
import lib

__import__("m").v = lib.C()
