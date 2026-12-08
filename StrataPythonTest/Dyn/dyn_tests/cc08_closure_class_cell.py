# The __closure__ of a method that uses super() holds its class's __class__ cell, which stays a
# machine cell: the read stops with a gap.
class A:
    def m(self):
        return 1

class B(A):
    def m(self):
        return super().m() + 1

print(B().m())
print(B.m.__closure__[0].cell_contents is B)
