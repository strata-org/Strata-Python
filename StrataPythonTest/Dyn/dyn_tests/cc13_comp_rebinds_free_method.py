# A comprehension in a method rebinds a variable of the function around the class.
def outer():
    x = 0
    class C:
        def m(self):
            r = [lambda: x for x in "ab"]
            return x, r[0]()
    return C().m(), x
print(outer())
