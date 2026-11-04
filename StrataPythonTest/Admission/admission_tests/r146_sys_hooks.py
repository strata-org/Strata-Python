# A program can't install a hook that CPython calls, even with a model of sys: a monitoring
# tool, an audit hook, a hook for uncaught or unraisable exceptions, or a trace or profile
# function.
import sys
from sys import addaudithook, settrace


def hook(*args) -> None:
    pass


sys.monitoring.use_tool_id(0, "tool")
sys.addaudithook(hook)
h = sys.excepthook
sys.unraisablehook = hook
getattr(sys, "excepthook")
sys.setprofile(None)
