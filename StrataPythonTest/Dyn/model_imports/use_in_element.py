# A model attribute as the element of `in`, compared with == to other values.
import boto3
print(boto3.client in [1, 2])
