from demo_task import report

def hh(x):
    return x

def g():
    hh = 1
    del hh
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
