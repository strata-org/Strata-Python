# Reads the names of the adapters' module's globals: no global of the program.
import boto3
try:
    print(client)
except NameError:
    print("no adapter global")
try:
    print(_region)
except NameError:
    print("no adapter global")
print(boto3.client("s3"))
