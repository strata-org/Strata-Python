# Uses a model attribute as a dict key.
import boto3
d = {boto3.client: 1}
print(len(d))
