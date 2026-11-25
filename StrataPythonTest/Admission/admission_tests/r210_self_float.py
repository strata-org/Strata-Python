# A call through the class may pass a float as a method's first parameter, e.g. C.h(1.5), so
# self.hex(), which may read float.hex, is rejected (unmodelled-member).
class C:
    def h(self):
        return self.hex()


r = C.h(1.5)
print(r)
