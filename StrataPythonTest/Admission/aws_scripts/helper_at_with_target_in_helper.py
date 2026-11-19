from demo_task import report

def hh(x):
    return x

def g():
    with report as hh:
        pass
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
