# Stores a model attribute in a list and a dict, and passes it to a function that calls it.
import boto3


def call(f, x):
    return f(x)


def main():
    fs = [boto3.client]
    d = {"c": boto3.client}
    print(call(fs[0], "s3"), d["c"]("ec2"))


main()
