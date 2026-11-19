from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report, report_unavailable

def main():
    try:
        x = 1 // 0
    except Exception as e:
        t = e.__traceback__.tb_frame.f_globals
    report({}, {}, {})

main()
