# Test: the text of an exception whose class's own MRO puts KeyError before a user __str__
class Mix(BaseException):
    def __str__(self): return "Mix-str"
class M(type):
    def mro(cls):
        if cls.__name__ == "E":
            return (cls, KeyError, LookupError, Exception, Mix, BaseException, object)
        return super().mro()
class E(Mix, KeyError, metaclass=M):
    pass
print([k.__name__ for k in E.__mro__])
print(str(E("x")))
raise E("x")
