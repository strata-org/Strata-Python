# __spec__ in the module, with its submodules: a missing attribute stops with a gap.
import __main__
class Spec:
    _initializing = False
    _uninitialized_submodules = ["nothere"]
__spec__ = Spec()
try:
    __main__.nothere
except AttributeError as x:
    print(x)
