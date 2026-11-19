from demo_task import report

def hh(x):
    return x

def g():
    def h(x: hh):
        return 0
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
