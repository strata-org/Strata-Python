from demo_task import report

def hh(x):
    return x

def g():
    report(hh, {}, {})
    report(0, {}, {})

def main():
    y = hh(1)
    g()

main()
