from demo_task import report

def hh(x):
    return x

def g():
    try:
        x = 1
    except Exception as hh:
        pass
    report({}, {}, {})

def main():
    y = hh(1)
    g()

main()
