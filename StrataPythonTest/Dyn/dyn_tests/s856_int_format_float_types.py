# int.__format__ with the float presentation types e, E, f, F, g, G and % formats float(x), which
# calls the __float__ of an int subclass, and raises its errors; the other types format the int.
class I(int):
    def __float__(self):
        print("I.__float__")
        return 1.25
class R(int):
    def __float__(self):
        raise ValueError("no float")
class W(int):
    def __float__(self):
        return "x"
print(f'{I(5):.1e}', f'{I(5):g}', f'{I(5):%}', f'{I(5):10.2f}')
print(f'{I(5):E}', f'{I(5):G}')
print(I(5).__format__('f'), int.__format__(I(5), 'F'))
print('{:f}'.format(I(5)))
print(f'{I(5):d}', f'{I(5):x}', f'{I(5)}', f'{I(5):5}')
print('%f' % I(5))
print(f'{5:f}', f'{True:f}', f'{2**70:e}')
def t(f):
    try:
        print(f())
    except (ValueError, TypeError) as e:
        print(type(e).__name__, e)
t(lambda: f'{R(5):f}')
t(lambda: f'{W(5):f}')
t(lambda: f'{W(5):d}')
t(lambda: f'{I(5):z}')
t(lambda: f'{W(5):,f}')
# The built-in format() stops with a gap, so it comes last.
print(format(I(5), '.3f'))
