# A model attribute as issubclass()'s second argument.
import botocore.client
print(issubclass(int, botocore.client.Config))
