from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    try:
        x = 1
    except Exception as call_boto3:
        pass
    report({}, {}, {})

main()
