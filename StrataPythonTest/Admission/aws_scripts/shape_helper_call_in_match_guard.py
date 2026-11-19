from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    match 1:
        case _ if h(1):
            pass
    report({}, {}, {})

main()
