# isinstance with a model attribute as its value argument, where the SDK's object is a class.
import botocore.client
print(isinstance(botocore.client.Config, type))
