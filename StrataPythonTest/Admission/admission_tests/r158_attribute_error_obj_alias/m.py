# As in r157_attribute_error_obj, with the module that e.obj holds bound to a name: a.y, which a
# binds inside a loop, is rejected.
import a


def hook(frame, event, arg) -> None:
    pass


try:
    print(a.y)
except AttributeError as e:
    s = e.obj.sys
    s._setprofileallthreads(hook)
    s.setrecursionlimit(60)
    print(len(s.modules))
