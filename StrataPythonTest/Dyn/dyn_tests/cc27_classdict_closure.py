# A method that reads __classdict__ gets the class's implicit __classdict__ cell, and so does the
# translation.
class C:
    def m(self):
        return __classdict__

print(type(C().m()).__name__, C.m.__closure__ is None)
