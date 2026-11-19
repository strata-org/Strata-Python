from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(a, b):
    return a == b

def main():
    xs = [1, 2]
    d = {str(x): True for x in xs if h(x, 1)}
    report({}, {}, {})

main()
