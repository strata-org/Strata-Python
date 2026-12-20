# A negative instance of a subclass of int that defines only __neg__, with more than 48 bits,
# compared with a negative float: int's comparison gives NotImplemented, and CPython's float
# comparison then calls the instance's __neg__, which the model doesn't do yet: it stops with a
# gap.
class I(int):
    def __neg__(self):
        print("I.__neg__")
        return int.__neg__(self)
print(I(-5) == -5.0)
print(I(-(2**53)) == -2.0**53)
