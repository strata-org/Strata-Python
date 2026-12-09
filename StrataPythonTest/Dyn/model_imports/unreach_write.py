# Binds the names of the adapters' module's globals in the program: the adapter is unchanged.
import boto3
client = None
_region = None
print(boto3.client("s3"))
