# The __closure__ of a function whose default is not a constant: the default's cell is a machine
# cell, so the read stops with a gap.
def make(n):
    def f(k=n):
        return k
    return f

f = make(3)
print(f())
print(f.__closure__)
