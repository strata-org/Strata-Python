# __spec__ in the module: CPython reads __spec__._initializing, so a missing attribute stops with a gap.
import __main__
class Spec:
    @property
    def _initializing(self):
        print("spec read")
        return True
__spec__ = Spec()
try:
    __main__.nothere
except AttributeError as x:
    print(x)
print(hasattr(__main__, "nothere"), getattr(__main__, "nothere", "dflt"))
