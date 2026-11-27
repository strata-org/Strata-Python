# The demo script's repair, with each AWS call written as a call of its model function: two
# helpers, each called once inside a comprehension of main. Both helpers are inlined.
from _pyhard_aws import _pyhard_call_dynamodb_DescribeKinesisStreamingDestination, _pyhard_call_dynamodb_ListTables, _pyhard_call_ec2_DescribeRegions, _pyhard_read_dynamodb_ListTables_TableNames
from demo_task import report, report_unavailable

def table_names(region):
    try:
        page = _pyhard_call_dynamodb_ListTables(region_name=region, params={"Limit": 100})
    except Exception:
        return None
    if "LastEvaluatedTableName" in page:
        return None
    if "TableNames" not in page:
        return None
    return [name for name in _pyhard_read_dynamodb_ListTables_TableNames(page)]

def streams(region, name):
    try:
        d = _pyhard_call_dynamodb_DescribeKinesisStreamingDestination(region_name=region,
                                                                     params={"TableName": name})
    except Exception:
        return False
    active = [dest for dest in d.get("KinesisDataStreamDestinations", [])
              if dest.get("DestinationStatus") == "ACTIVE"]
    return len(active) > 0

def main():
    try:
        resp = _pyhard_call_ec2_DescribeRegions(region_name="us-east-1", params={})
    except Exception:
        report_unavailable()
        return
    regions = [r["RegionName"] for r in resp.get("Regions", []) if "RegionName" in r]
    listings = [(region, table_names(region)) for region in regions]
    failed = {region: True for region, names in listings if names is None}
    read_tables = {region + "/" + name: True
                   for region, names in listings if names is not None
                   for name in names}
    streaming = {region + "/" + name: True
                 for region, names in listings if names is not None
                 for name in names if streams(region, name)}
    report(read_tables, failed, streaming)

main()
