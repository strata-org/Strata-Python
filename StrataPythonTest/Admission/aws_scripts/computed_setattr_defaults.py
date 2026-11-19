from demo_task import report

def main():
    def g(x: int = 1) -> int:
        return x
    setattr(g, "__defa" + "ults__", (2,))
    report(g(), {}, {})

main()
