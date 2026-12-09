# `is` of a model attribute and another value: an SDK class is the class of what it returns.
import boto3
print(type(boto3.Session()) is boto3.Session)
