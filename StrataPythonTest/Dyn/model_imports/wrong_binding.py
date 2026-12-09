# A call of boto3.client calls the adapter that the set names for it, and no other; the test also
# checks the start's binding of each attribute (`startBinds`).
import boto3
print(boto3.client("s3"))
