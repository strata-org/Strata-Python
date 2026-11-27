# A helper that writes a global, called with the results of two other helpers: all three inlined.
def h(a, b):
    global count
    count = a + b
    print("in h", a, b)
    return count

def arg1(x):
    print("arg1", x)
    return x

def arg2(x):
    print("arg2", x)
    return x

def main():
    v = h(arg1(1), arg2(2))
    print("report", v, count)

main()
