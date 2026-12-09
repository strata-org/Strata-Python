# Calls str() on a model attribute.
import boto3
print(str(boto3.client).startswith("<function"))
