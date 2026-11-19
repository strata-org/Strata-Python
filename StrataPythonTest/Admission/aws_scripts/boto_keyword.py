from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    report(read_tables={}, failed={}, streaming={})
    x = dict(call_boto3=1)

main()
