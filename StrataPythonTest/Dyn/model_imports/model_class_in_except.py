from botocore.exceptions import ClientError
try:
    int("x")
except (ClientError, ValueError):
    print("caught")
