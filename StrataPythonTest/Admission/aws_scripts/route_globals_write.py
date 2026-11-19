from demo_task import report

def main():
    g = lambda: 0
    g.__globals__['call_boto3'] = print
    report({}, {}, {})

main()
