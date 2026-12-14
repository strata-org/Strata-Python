# In CPython 3.12, a method's read of __classdict__ gives the namespace of its class, which the
# pass doesn't model, so it rejects the read.
class C:
    def names(self) -> list[str]:
        return sorted(__classdict__)


print(C().names())
