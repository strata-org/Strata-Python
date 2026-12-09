# Passes a model attribute to built-ins that call it, as the key of sorted() and of min(). The key
# counts each of its calls in the entry it reads, so the counts show how often each built-in called
# it, once for each element, and the order shows that the keys were compared.
import boto3


def main():
    class Entry:
        def __init__(self, name, region):
            self.name = name
            self.region = region
            self.lookups = 0

        def __repr__(self):
            return self.name

    entries = [Entry("s3", "us-west-2"), Entry("ec2", "eu-west-1"), Entry("iam", "us-east-1")]
    print(sorted(entries, key=boto3.region_of), [e.lookups for e in entries])
    print(min(entries, key=boto3.region_of), [e.lookups for e in entries])


main()
