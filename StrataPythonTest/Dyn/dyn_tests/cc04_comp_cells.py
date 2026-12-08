# A comprehension variable that a lambda captures gets a new cell at each run of the comprehension,
# and the function's own variable of the same name keeps its value.
def f():
    x = 0
    g = lambda: x
    fs = [lambda: x for x in range(3)]
    return x, g(), [h() for h in fs]
print(f())

def runs():
    out = []
    for i in range(2):
        out.append([lambda: y for y in range(i, i + 2)])
    return [[h() for h in r] for r in out]
print(runs())

def nested():
    r = [[lambda: x for x in range(2)] for x in range(3)]
    return r[0][0](), r[2][1]()
print(nested())

def reads_itself():
    try:
        [lambda: x for _ in range(1) for x in [x]]
    except Exception as e:
        print(type(e).__name__, e)
reads_itself()

x = 7
fs = [lambda: x for x in range(3)]
print(x, fs[0]())
