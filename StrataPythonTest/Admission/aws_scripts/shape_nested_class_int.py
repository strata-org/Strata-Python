from demo_task import report

def main():
    class C:
        def __int__(self) -> int:
            return True
        def __index__(self) -> int:
            return True
    c = C()
    report(int(c), {}, {})

main()
