# A program class may reach a function as a value, here k, and k.m(1.5) calls the method K.m with
# a float as its first parameter: so self.hex(), which may read float.hex, is rejected
# (unmodelled-member).
class K:
    def m(self) -> str:
        return self.hex()


def call(k):
    return k.m(1.5)


print(call(K))
