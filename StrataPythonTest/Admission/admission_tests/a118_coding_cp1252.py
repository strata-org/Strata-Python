# -*- coding: cp1252 -*-
# The coding line declares cp1252, and the bytes below are UTF-8: CPython 3.12 decodes them as
# cp1252, so s holds five characters, and it compiles and runs the program. The AST's columns after
# them count the UTF-8 bytes of the five characters, which the file doesn't hold, so the pass
# rejects the module (unmodelled-syntax).
s = "café"
print(s)
