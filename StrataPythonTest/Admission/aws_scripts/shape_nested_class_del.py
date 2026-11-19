from demo_task import report

def main():
    class C:
        def __del__(self) -> None:
            pass
    c = C()
    report({}, {}, {})

main()
