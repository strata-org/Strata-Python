from demo_task import report

class C:
    pass

def main():
    n = "ma" + "in"
    setattr(C, n, 1)
    report({}, {}, {})

main()
