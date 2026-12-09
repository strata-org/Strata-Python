# Adds an attribute to a model module through `object.__setattr__`.
import boto3
try:
    object.__setattr__(boto3, "extra", 42)
except (TypeError, AttributeError) as e:
    print(type(e).__name__)
else:
    print("wrote")
