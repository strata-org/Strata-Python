# from __main__ import x, with __path__ in the module's dict: importlib's _handle_fromlist calls the
# builtins isinstance and hasattr, so it stops with a gap.
__path__ = []
x = 1
from __main__ import x
print(x)
