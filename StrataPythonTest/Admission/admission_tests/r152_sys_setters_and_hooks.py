# Every member of sys that sets a setting or a hook of CPython, or is a hook, is rejected, also
# with a model of sys, since the pass admits only the members that read a fact about the
# interpreter. For example, sys._settraceallthreads installs, in every thread, a trace function
# that CPython calls whenever a function is entered.
import sys
from sys import setswitchinterval


def hook(*args) -> None:
    pass


sys._settraceallthreads(hook)
sys._setprofileallthreads(hook)
sys.breakpointhook()
sys.set_asyncgen_hooks(hook, hook)
sys.setdlopenflags(2)
sys.activate_stack_trampoline("perf")
