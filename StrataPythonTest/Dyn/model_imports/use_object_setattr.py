# Writes a model module's attribute through `object.__setattr__`, which passes `setattr`'s gate:
# here its own value.
import boto3
try:
    object.__setattr__(boto3, "client", boto3.client)
except (TypeError, AttributeError) as e:
    print(type(e).__name__)
else:
    print("set same value")
