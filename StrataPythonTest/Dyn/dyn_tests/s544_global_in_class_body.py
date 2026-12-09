# `global x` in a class body, and in a method.
x = 0
class C:
    global x
    x = 1
    def m(self):
        global x
        x = 2
print(x)
C().m()
print(x)
