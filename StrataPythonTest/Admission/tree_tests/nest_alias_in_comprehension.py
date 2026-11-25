Q=[c for c in "ab"]
from demo_task import report, report_unavailable


def helper() -> int:
    return 1


def main():
    try:
        resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                          region_name="us-east-1", params={"X": helper})
    except Exception:
        report_unavailable()
        return
    report({}, {}, {})


main()
