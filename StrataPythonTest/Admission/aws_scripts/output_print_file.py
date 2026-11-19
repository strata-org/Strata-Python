import sys
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    print("x", file=sys.stderr)
    report({}, {}, {})

main()
