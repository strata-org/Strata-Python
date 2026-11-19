from demo_task import report

def hh(x):
    return x

def g():
    x: "hh" = 1
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
