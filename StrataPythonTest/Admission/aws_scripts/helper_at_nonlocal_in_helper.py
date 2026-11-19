from demo_task import report

def hh(x):
    return x

def g():
    def h():
        hh = 1
        def k():
            nonlocal hh
            hh = 2
        return k
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
