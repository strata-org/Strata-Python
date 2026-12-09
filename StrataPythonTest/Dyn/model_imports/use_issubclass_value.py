# A model attribute as issubclass()'s first argument.
import botocore.client
print(issubclass(botocore.client.Config, object))
