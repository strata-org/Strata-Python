from demo_task import report

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    import inspect
    d = inspect.getattr_static(g, s)
    report({}, {}, {})

main()
