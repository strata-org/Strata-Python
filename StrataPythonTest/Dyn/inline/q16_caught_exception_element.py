# A caught exception inside a compared tuple: the check accepts it; the lowering must fail a check on the
# exception, which is of none of the exact types. Its class may have a special method that the comparison
# runs.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={"DryRun": False})
    except Exception as e:
        r = [(e,) == ("x",) for x in [0]]
        report({}, {}, {})
        return
    report({}, {}, {})

main()
