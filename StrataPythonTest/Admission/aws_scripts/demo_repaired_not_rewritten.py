from demo_task import report, report_unavailable

def table_names(region):
    try:
        page = call_boto3(service_name="dynamodb", operation_name="ListTables",
                          region_name=region, params={"Limit": 100})
    except Exception:
        return None
    if "LastEvaluatedTableName" in page:
        return None
    if "TableNames" not in page:
        return None
    return [name for name in page.get("TableNames", [])]

def streams(region, name):
    try:
        d = call_boto3(service_name="dynamodb",
                       operation_name="DescribeKinesisStreamingDestination",
                       region_name=region, params={"TableName": name})
    except Exception:
        return False
    active = [dest for dest in d.get("KinesisDataStreamDestinations", [])
              if dest.get("DestinationStatus") == "ACTIVE"]
    return len(active) > 0

def main():
    try:
        resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                          region_name="us-east-1")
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
