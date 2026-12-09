# Two names of one SDK class: `boto3.Session` is `boto3.session.Session`.
import boto3
import boto3.session
print(boto3.Session is boto3.session.Session)
