# __debug__ is the constant True, also in a class body whose namespace holds __debug__ = False.
class Meta(type):
    @classmethod
    def __prepare__(mcls, name, bases):
        return {"__debug__": False}


class C(metaclass=Meta):
    if __debug__:
        seen = "on"
    else:
        seen = "off"


def f():
    return __debug__


def g():
    global __debug__
    return not __debug__


print(C.seen, f(), g(), __debug__)
