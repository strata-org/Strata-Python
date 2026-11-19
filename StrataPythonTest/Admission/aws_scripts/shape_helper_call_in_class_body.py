from demo_task import report

def h(x):
    return x

def main():
    class C:
        y = h(1)
    report({}, {}, {})

main()
