# Hashes a tuple that holds a model attribute.
import boto3
print(hash((boto3.client,)) == hash((boto3.client,)))
