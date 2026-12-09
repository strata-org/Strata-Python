# __spec__ in the module: import __main__ stops with a gap.
class Spec:
    @property
    def _initializing(self):
        print("spec read")
        return False
__spec__ = Spec()
import __main__
print("imported")
def f():
    import __main__ as m
    return m.f is f
print(f())
