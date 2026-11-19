from demo_task import report

def main():
    def h():
        main = 1
        def k():
            nonlocal main
            main = 2
        return k
    report({}, {}, {})

main()
