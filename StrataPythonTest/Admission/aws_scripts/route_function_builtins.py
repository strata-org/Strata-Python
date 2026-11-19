from demo_task import report

def main():
    g = lambda: 0
    b = g.__builtins__
    report({}, {}, {})

main()
