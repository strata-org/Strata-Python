# As in r157_attribute_error_obj, but a library raises the AttributeError, whose obj is sys if lib.f
# reads sys.nope. The model class K declares settrace, so the member rules count e.obj.settrace as a
# read that may succeed, and the pass admits e.obj.settrace(hook): the verdict rests on the trusted
# assumption that no value that a library raises reaches a module object.
import lib

seen = [0]


def hook(frame, event, arg) -> None:
    seen[0] = seen[0] + 1


def g() -> int:
    return 1


try:
    lib.f()
except AttributeError as e:
    e.obj.settrace(hook)
x = g()
print(seen[0])
