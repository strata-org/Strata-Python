from demo_task import report

def main():
    exec("x = 1")
    c = compile("1", "f", "eval")
    report({}, {}, {})

main()
