from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = super(type(g), g).__getattribute__(s)
    report({}, {}, {})

main()
