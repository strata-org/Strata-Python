# The demo script's first draft, with each AWS call written as a call of its model function: two
# helpers, each called once inside a comprehension of main. Both helpers are inlined.
from _pyhard_aws import _pyhard_call_dynamodb_DescribeKinesisStreamingDestination, _pyhard_call_dynamodb_DisableKinesisStreamingDestination, _pyhard_call_dynamodb_ListTables, _pyhard_call_ec2_DescribeRegions, _pyhard_read_dynamodb_ListTables_TableNames
from demo_task import report

def table_names(region):
    try:
        page = _pyhard_call_dynamodb_ListTables(region_name=region, params={"Limit": 10})
    except Exception:
        return []
    return [name for name in _pyhard_read_dynamodb_ListTables_TableNames(page)]

def streams(region, name):
    try:
        d = _pyhard_call_dynamodb_DescribeKinesisStreamingDestination(region_name=region,
                                                                     params={"TableName": name})
    except Exception:
        return False
    dest = d["KinesisStreamingDestinationDescription"]
    if dest.get("DestinationStatus") == "ENABLE_FAILED":
        _pyhard_call_dynamodb_DisableKinesisStreamingDestination(
            region_name=region, params={"TableName": name, "StreamArn": dest["StreamArn"]})
    return dest.get("StreamArn") is not None

def main():
    resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={})
    regions = [r["RegionName"] for r in resp["Regions"]]
    listings = [(region, table_names(region)) for region in regions]
    read_tables = {region + "/" + name: True
                   for region, names in listings for name in names}
    failed = {}
    streaming = {region + "/" + name: True
                 for region, names in listings for name in names
                 if streams(region, name)}
    report(read_tables, failed, streaming)

main()
