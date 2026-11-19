from demo_task import report

def hh(x):
    return x

def g():
    import hh.sub
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
