# `object.__eq__` and `__ne__` compare by identity, which stops on a model attribute and any other
# value, as `is` does.
import boto3
print(object().__eq__(boto3.client), object().__ne__(boto3.client))
