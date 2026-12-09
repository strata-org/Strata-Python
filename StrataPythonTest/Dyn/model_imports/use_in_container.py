# A model attribute as the container of `in`.
import boto3
try:
    print("s3" in boto3.client)
except TypeError:
    print("no in")
