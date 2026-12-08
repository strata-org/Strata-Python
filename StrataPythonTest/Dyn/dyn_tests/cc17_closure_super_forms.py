# Each way that a method can name super gives it a __class__ cell in CPython: the bare name, a
# comprehension, dead code, and a lambda in the class body. The scope pass finds each one, as the
# symtable shows, so the __closure__ of each stops with a gap while __class__ is a machine cell.
class A:
    def bare(self):
        return super

    def comp(self):
        return [super for _ in range(1)]

    def dead(self):
        if False:
            super()
        return 1

    f = lambda self: super


print(A().dead())
print(A.bare.__closure__ is None)
