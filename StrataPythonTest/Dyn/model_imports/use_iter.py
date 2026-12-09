# Iterates over a model attribute.
import boto3
try:
    for x in boto3.client:
        print(x)
except TypeError:
    print("not iterable")
