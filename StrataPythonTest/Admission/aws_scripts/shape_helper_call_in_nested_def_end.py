from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h():
    return 1

def main():
    def g():
        return h()
    y = g()
    report({}, {}, {})

main()
