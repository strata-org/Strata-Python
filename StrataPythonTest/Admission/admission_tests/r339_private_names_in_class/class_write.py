# In a method of C, CPython reads __K as _C__K, the class K, so the method writes K.x. The pass
# rejects the read.
class K:
    def __init__(self) -> None:
        self.x = 0


_C__K = K


class C:
    def m(self) -> None:
        __K.x = 1


C().m()
print(K().x)
