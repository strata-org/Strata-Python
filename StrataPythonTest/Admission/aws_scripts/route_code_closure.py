from demo_task import report

def main():
    g = lambda: 0
    c = g.__code__
    d = g.__closure__
    report({}, {}, {})

main()
