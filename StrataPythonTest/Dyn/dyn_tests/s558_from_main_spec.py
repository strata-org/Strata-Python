# __spec__ in the module: from __main__ import x stops with a gap.
class Spec:
    @property
    def _initializing(self):
        print("spec read")
        return False
__spec__ = Spec()
x = 1
from __main__ import x as y
print(y)
