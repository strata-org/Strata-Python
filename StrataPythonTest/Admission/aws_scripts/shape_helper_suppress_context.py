from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def h(x):
    return x

def main():
    try:
        y = h(1)
    except Exception as e:
        c = e.__suppress_context__
    report({}, {}, {})

main()
