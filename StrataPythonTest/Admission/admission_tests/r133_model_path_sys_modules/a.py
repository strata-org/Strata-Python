# A model value must reach a module only through the program's imports (see
# r132_model_path_builtins). sys.modules is a path without an import edge: a stores a lib.C in the
# module m without importing it, and d, which imports m but no model module, reads it back. The
# pass rejects the use of sys.modules.
import lib
import sys

sys.modules["m"].v = lib.C()
