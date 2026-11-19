from demo_task import report

def hh(x):
    return x

def g():
    x = f"{1:{hh}}"
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
