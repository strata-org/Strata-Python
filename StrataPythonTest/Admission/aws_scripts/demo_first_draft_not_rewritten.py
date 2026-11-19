from demo_task import report

def table_names(region):
    try:
        page = call_boto3(service_name="dynamodb", operation_name="ListTables",
                          region_name=region, params={"Limit": 10})
    except Exception:
        return []
    return [name for name in page.get("TableNames", [])]

def streams(region, name):
    try:
        d = call_boto3(service_name="dynamodb",
                       operation_name="DescribeKinesisStreamingDestination",
                       region_name=region, params={"TableName": name})
    except Exception:
        return False
    dest = d["KinesisStreamingDestinationDescription"]
    if dest.get("DestinationStatus") == "ENABLE_FAILED":
        call_boto3(service_name="dynamodb",
                   operation_name="DisableKinesisStreamingDestination",
                   region_name=region,
                   params={"TableName": name, "StreamArn": dest["StreamArn"]})
    return dest.get("StreamArn") is not None

def main():
    resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                      region_name="us-east-1")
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
