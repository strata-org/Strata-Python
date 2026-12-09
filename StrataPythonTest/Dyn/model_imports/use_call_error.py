# A call of a model attribute that its arguments don't fit raises the callable's own TypeError.
import boto3
try:
    boto3.client()
except TypeError as e:
    print(e)
