# An uncaught AttributeError on an instance whose class's __dir__ returns dir() of __main__, which
# defines a printing __dir__: CPython's "Did you mean" suggestion calls the instance's __dir__ and
# so the module's, but the semantics doesn't run the instance's __dir__ and gives no gap (a known
# wrong result). The method calls dir through another name: the ref-to-reg test counts a call of
# dir as a read of the method's frame.
import __main__ as m

names_of = dir

def __dir__():
    print("module hook")
    return ["total"]

class Proxy:
    def __dir__(self):
        return names_of(m)

print("before")
Proxy().totl
