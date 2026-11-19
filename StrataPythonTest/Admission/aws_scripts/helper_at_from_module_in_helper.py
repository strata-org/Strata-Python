from demo_task import report

def hh(x):
    return x

def g():
    from hh import x
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
