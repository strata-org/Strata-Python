# Deletes a model module's attribute through `object.__delattr__`.
import boto3
try:
    object.__delattr__(boto3, "_region")
except (TypeError, AttributeError) as e:
    print(type(e).__name__)
else:
    print("deleted")
