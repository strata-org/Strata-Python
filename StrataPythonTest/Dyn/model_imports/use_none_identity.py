# `is` of a model attribute and another value: an SDK attribute may be `None`.
import boto3
print(boto3.client is not None)
