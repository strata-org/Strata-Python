# A caught exception as a value of a dict that a comparison compares: the check accepts it; the lowering
# must fail a check on the dict's value, which is of none of the exact types.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={"DryRun": False})
    except Exception as e:
        d = {"a": e}
        r = [d == {"a": 1} for x in [0]]
        report({}, {}, {})
        return
    report({}, {}, {})

main()
