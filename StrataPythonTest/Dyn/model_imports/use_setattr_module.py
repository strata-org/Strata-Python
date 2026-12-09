# Writes a model module's attribute through `setattr`: its own value.
import boto3
try:
    setattr(boto3, "client", boto3.client)
except (TypeError, AttributeError) as e:
    print(type(e).__name__)
else:
    print("set same value")
