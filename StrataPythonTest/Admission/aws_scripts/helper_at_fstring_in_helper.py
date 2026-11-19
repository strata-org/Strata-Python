from demo_task import report

def hh(x):
    return x

def g():
    x = f"{hh}"
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
