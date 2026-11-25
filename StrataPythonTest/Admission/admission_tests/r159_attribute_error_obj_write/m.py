# As in r157_attribute_error_obj, with a write through e.obj, which would replace a.f: a.y, which a
# binds inside a loop, is rejected.
import a


def one() -> int:
    return 1


try:
    print(a.y)
except AttributeError as e:
    e.obj.f = one
print(a.f())
