# Without a model of sys, the import of sys is rejected as not supported yet, and each denied
# member of sys is still rejected by design.
import sys
from sys import excepthook, setrecursionlimit

sys.set_int_max_str_digits(640)
a = sys.addaudithook
sys.monitoring.use_tool_id(0, "tool")
h = sys.unraisablehook
