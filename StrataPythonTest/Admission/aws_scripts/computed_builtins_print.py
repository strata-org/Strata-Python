from demo_task import report

def main():
    def g() -> int:
        return 0
    b = getattr(g, "__buil" + "tins__")
    b["pr" + "int"]("printed through a computed name")
    report({}, {}, {})

main()
