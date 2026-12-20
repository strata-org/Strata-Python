# The TypeError of a bytes concatenation names the types of both operands, the right one first.
class B(bytes):
    pass
class Outer:
    class N(bytes):
        pass
def t(f):
    try:
        print(f())
    except TypeError as e:
        print(e)
t(lambda: B(b'a') + 1)
t(lambda: bytes.__add__(B(b'a'), 1))
t(lambda: B(b'a').__add__('x'))
t(lambda: B(b'a') + [])
t(lambda: Outer.N(b'a') + 1)
x = B(b'a')
try:
    x += 1
except TypeError as e:
    print(e)
t(lambda: b'a' + 1)
t(lambda: 1 + B(b'a'))
t(lambda: B(b'a') + B(b'b'))
t(lambda: bytes.__add__(b'a', B(b'b')))
