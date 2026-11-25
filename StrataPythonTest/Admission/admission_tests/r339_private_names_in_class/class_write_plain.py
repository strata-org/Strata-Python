# As class_write.py, with one name: the write is rejected (rigid-shapes).
class K:
    def __init__(self) -> None:
        self.x = 0


KK = K


class C:
    def m(self) -> None:
        KK.x = 1


C().m()
print(K().x)
