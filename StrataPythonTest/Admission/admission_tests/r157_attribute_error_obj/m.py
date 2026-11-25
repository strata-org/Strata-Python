# A failed read of an attribute of a program module raises AttributeError, whose obj is the
# module, so the program would get the module as a value. So another module may read only a name
# that the module binds once at its top level, outside compound statements: a.y, which a binds
# inside a loop, is rejected.
import a

seen = [0]


def hook(frame, event, arg) -> None:
    seen[0] = seen[0] + 1


def g() -> int:
    return 1


try:
    print(a.y)
except AttributeError as e:
    e.obj.sys.settrace(hook)
x = g()
print(seen[0])
