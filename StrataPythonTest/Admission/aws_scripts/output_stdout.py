import sys
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    sys.stdout.write("x")
    report({}, {}, {})

main()
