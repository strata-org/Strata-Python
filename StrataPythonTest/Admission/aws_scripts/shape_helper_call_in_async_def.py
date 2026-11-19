from demo_task import report

def h(x):
    return x

def main():
    async def g():
        return h(1)
    report({}, {}, {})

main()
