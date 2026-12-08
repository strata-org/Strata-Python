# Test: the text of an exception whose class finds __str__ on a user class after Exception
class Mix(BaseException):
    def __str__(self): return "Mix-str"
class M(type):
    def mro(cls):
        return (cls, Exception, Mix, BaseException, object) if cls.__name__ == "E" else super().mro()
class E(Mix, Exception, metaclass=M):
    pass
print([k.__name__ for k in E.__mro__])
print(str(E("x")))
raise E("x")
