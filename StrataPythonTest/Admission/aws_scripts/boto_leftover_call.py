from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    call_boto3(service_name="ec2", operation_name="DescribeRegions", region_name="us-east-1")
    report({}, {}, {})

main()
