# The __closure__ of a function with a default: the function object keeps the default, which is
# no capture, so __closure__ is None.
def make(n):
    def f(k=n):
        return k
    return f

f = make(3)
print(f())
print(f.__closure__)
