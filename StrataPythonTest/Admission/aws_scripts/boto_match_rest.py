from demo_task import report

def main():
    x = [1, 2]
    match x:
        case [1, *call_boto3]:
            pass
    d = {"a": 1}
    match d:
        case {"a": 1, **main}:
            pass
    report({}, {}, {})

main()
