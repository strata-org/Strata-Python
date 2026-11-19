from demo_task import report

def main():
    def h():
        call_boto3 = 1
        def k():
            nonlocal call_boto3
            call_boto3 = 2
        return k
    report({}, {}, {})

main()
