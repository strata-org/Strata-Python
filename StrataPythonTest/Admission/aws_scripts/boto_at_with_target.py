from demo_task import report

def main():
    with report as call_boto3:
        pass
    report({}, {}, {})

main()
