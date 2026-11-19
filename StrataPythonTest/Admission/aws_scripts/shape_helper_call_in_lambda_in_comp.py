from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    y = [(lambda: h(1)) for x in [1]]
    report({}, {}, {})

main()
