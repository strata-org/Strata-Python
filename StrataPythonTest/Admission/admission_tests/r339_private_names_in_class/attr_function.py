# In a method of C, CPython reads attr_lib.__f as attr_lib._C__f, which returns a str, so the
# method raises TypeError. The pass rejects the attribute.
import attr_lib


class C:
    def m(self) -> int:
        return attr_lib.__f() + 1


print(C().m())
