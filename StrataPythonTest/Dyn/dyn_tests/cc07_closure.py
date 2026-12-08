# A function's __closure__ holds its cell objects in the order of its free variables' names (its
# co_freevars), each cell's cell_contents is the variable's value, and closures over a variable
# share its cell.
def order():
    b = 1
    a = 2
    c = 3
    def g():
        return c + a + b
    return g

g = order()
print([cell.cell_contents for cell in g.__closure__])
print(type(g.__closure__).__name__, len(g.__closure__), type(g.__closure__[0]).__name__)

def shared():
    x = 1
    def get():
        return x
    def put(v):
        nonlocal x
        x = v
    return get, put

get, put = shared()
print(get.__closure__[0] is put.__closure__[0])
put(5)
print(get.__closure__[0].cell_contents, get())
get2, put2 = shared()
print(get.__closure__[0] is get2.__closure__[0])

def through():
    y = 7
    def mid():
        def inner():
            return y
        return inner
    return mid

mid = through()
inner = mid()
print(mid.__closure__[0] is inner.__closure__[0], inner.__closure__[0].cell_contents)

# The names are sorted after mangling: _K__x comes before _L, but __x would come after it.
class K:
    def m(self):
        __x = 4
        _L = 5
        def h():
            return __x + _L
        return h

print([cell.cell_contents for cell in K().m().__closure__])

def plain():
    return 1

print(plain.__closure__)

def empty():
    def h():
        return z
    cell = h.__closure__[0]
    try:
        cell.cell_contents
    except ValueError as e:
        print("ValueError", e)
    z = 9
    print(cell.cell_contents)
    del z
    try:
        cell.cell_contents
    except ValueError as e:
        print("ValueError", e)

empty()

try:
    hash(get.__closure__[0])
except TypeError as e:
    print("TypeError", e)
