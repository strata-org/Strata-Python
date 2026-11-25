# An element of a model call's result, in the list that `in` searches: the check accepts it; the element has
# an exact type by the premise answer-values.
from _pyhard_aws import _pyhard_call_ec2_DescribeRegions
from demo_task import report

def main():
    resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={"DryRun": False})
    regions = resp.get("Regions", [])
    r = [0 in regions for x in [0]]
    report({}, {}, {})

main()
