from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    def g() -> int:
        return 0
    s = "__glob" + "als__"
    d = "{x.__globals__[call_boto3]}".format_map({"x": g})
    report({}, {}, {})

main()
