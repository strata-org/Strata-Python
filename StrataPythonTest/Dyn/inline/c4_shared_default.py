# A function with a default, evaluated once when the function is defined: refused.
calls = []
def call_boto3(service_name, operation_name, region_name, params=None):
    calls.append(operation_name)
    return {}
def fresh(x, d={}):
    return d
def main():
    ds = [fresh(x) for x in ["a", "b"]]
    ds[0]["k"] = True
    if "k" in ds[1]:
        call_boto3(service_name="dynamodb", operation_name="DisableKinesisStreamingDestination",
                   region_name="us-east-1", params={"TableName": "t", "StreamArn": "a" * 40})
main()
print("write calls:", calls)
