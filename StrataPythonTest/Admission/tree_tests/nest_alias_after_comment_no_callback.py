# A top comment line, so that the call rewrite puts its import's ranges in this comment.
Q=[c for c in "ab"]
from demo_task import report, report_unavailable


def helper() -> int:
    return 1


def main():
    try:
        resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                          region_name="us-east-1")
    except Exception:
        report_unavailable()
        return
    report({}, {}, {})


main()
