# The identity of a model attribute: two reads, and `from ... import`, give the same object.
def main():
    import boto3
    from boto3 import client
    print(client is boto3.client, client is not client)


main()
