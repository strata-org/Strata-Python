from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    g = lambda: call_boto3(service_name="ec2", operation_name="X", region_name="r")
    report({}, {}, {})

main()
