# Calls repr() on a model attribute.
import boto3
print(repr(boto3.client).startswith("<function"))
