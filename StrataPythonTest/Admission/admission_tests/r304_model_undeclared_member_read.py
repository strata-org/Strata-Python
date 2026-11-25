# A read of a name that no type, no program class and no model class has, on a value that a model
# gives: a model lists the methods and class attributes of its library's classes, not the
# attributes that the library sets on an instance, so the read may succeed. The member rules
# reject it in a module that a model value may reach, instead of reading it as one that raises
# AttributeError.
import lib


def g(x):
    return x.yyy


print(g(lib.make()))
