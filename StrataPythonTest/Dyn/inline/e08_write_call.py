# An AWS write call inside a comprehension: accepted, since the check doesn't look at the access level.
from _pyhard_aws import _pyhard_call_dynamodb_DisableKinesisStreamingDestination

def main():
    out = [_pyhard_call_dynamodb_DisableKinesisStreamingDestination(region_name="r", params={"TableName": t})
           for t in ["a", "b"]]
    print(len(out))

main()
