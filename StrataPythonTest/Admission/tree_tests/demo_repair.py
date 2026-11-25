from demo_task import report, report_unavailable

def main():
    try:
        resp = call_boto3(service_name="ec2", operation_name="DescribeRegions",
                          region_name="us-east-1")
    except Exception:
        report_unavailable()
        return
    regions = []
    for r in resp.get("Regions", []):
        if "RegionName" in r:
            regions.append(r["RegionName"])

    read_tables = {}
    failed = {}
    streaming = {}
    for region in regions:
        try:
            page = call_boto3(service_name="dynamodb", operation_name="ListTables",
                              region_name=region, params={"Limit": 100})
        except Exception:
            failed[region] = True
            continue
        if "LastEvaluatedTableName" in page:
            failed[region] = True
            continue
        if "TableNames" not in page:
            failed[region] = True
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
            for dest in d.get("KinesisDataStreamDestinations", []):
                if dest.get("DestinationStatus") == "ACTIVE":
                    streaming[region + "/" + name] = True
    report(read_tables, failed, streaming)

main()
