# Frames, tracebacks and code objects reach the builtins, as attributes on any receiver or
# through sys.
import sys
import inspect

frame = sys._getframe(0)
gen = (x for x in [1])
b = gen.gi_frame.f_builtins
try:
    pass
except ValueError as e:
    tb = e.__traceback__.tb_frame
f = print.__self__
