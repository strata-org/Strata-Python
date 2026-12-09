import boto3
try:
    object.__setattr__(boto3, "client", lambda n: "rebound by the program")
except AttributeError:
    pass
print(boto3.client("s3"))
