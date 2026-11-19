from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    global h
    y = h(1)
    h = 0
    report({}, {}, {})

main()
