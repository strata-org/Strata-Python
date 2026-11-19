from demo_task import report

def hh(x):
    return x

def main():
    def h():
        hh = 1
        def k():
            nonlocal hh
            hh = 2
        return k
    report({}, {}, {})
    y = hh(1)

main()
