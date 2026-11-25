from demo_task import report

def main():
    resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                      region_name="us-east-1")
    region_list = resp["Regions"]
    regions = []
    for r in region_list:
        regions.append(r["RegionName"])

    read_tables = {}
    failed = {}
    streaming = {}
    for region in regions:
        try:
            page = call_boto3(service_name="dynamodb", operation_name="ListTables",
                              region_name=region, params={"Limit": 10})
        except Exception:
            continue
        names = page.get("TableNames", [])
        for name in names:
            read_tables[region + "/" + name] = True
            try:
                d = call_boto3(service_name="dynamodb",
                               operation_name="DescribeKinesisStreamingDestination",
                               region_name=region, params={"TableName": name})
            except Exception:
                continue
            dest = d["KinesisStreamingDestinationDescription"]
            if dest.get("StreamArn"):
                streaming[region + "/" + name] = True
            if dest.get("DestinationStatus") == "ENABLE_FAILED":
                call_boto3(service_name="dynamodb",
                           operation_name="DisableKinesisStreamingDestination",
                           region_name=region,
                           params={"TableName": name, "StreamArn": dest["StreamArn"]})
    report(read_tables, failed, streaming)

main()
