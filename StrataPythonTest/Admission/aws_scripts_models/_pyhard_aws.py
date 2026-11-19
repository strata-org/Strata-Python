# A stand-in for the PySpec models of the AWS operations that the call rewrite imports: one
# function per operation, whose params and result are TypedDicts.
from typing import List, TypedDict, NotRequired

_pyhard_shape_Region = TypedDict('_pyhard_shape_Region', {
    'RegionName': NotRequired[str],
})

_pyhard_shape_DescribeRegionsResult = TypedDict('_pyhard_shape_DescribeRegionsResult', {
    'Regions': NotRequired[List[_pyhard_shape_Region]],
})

_pyhard_shape_DescribeRegionsRequest = TypedDict('_pyhard_shape_DescribeRegionsRequest', {
    'DryRun': NotRequired[bool],
})

def _pyhard_call_ec2_DescribeRegions(*, region_name: str, params: _pyhard_shape_DescribeRegionsRequest) -> _pyhard_shape_DescribeRegionsResult:
    ...

_pyhard_shape_ListTablesInput = TypedDict('_pyhard_shape_ListTablesInput', {
    'ExclusiveStartTableName': NotRequired[str],
    'Limit': NotRequired[int],
})

_pyhard_shape_ListTablesOutput = TypedDict('_pyhard_shape_ListTablesOutput', {
    'TableNames': NotRequired[List[str]],
    'LastEvaluatedTableName': NotRequired[str],
})

_pyhard_shape_KinesisDataStreamDestination = TypedDict('_pyhard_shape_KinesisDataStreamDestination', {
    'StreamArn': NotRequired[str],
    'DestinationStatus': NotRequired[str],
})

_pyhard_shape_DescribeKinesisStreamingDestinationInput = TypedDict('_pyhard_shape_DescribeKinesisStreamingDestinationInput', {
    'TableName': str,
})

_pyhard_shape_DescribeKinesisStreamingDestinationOutput = TypedDict('_pyhard_shape_DescribeKinesisStreamingDestinationOutput', {
    'TableName': NotRequired[str],
    'KinesisDataStreamDestinations': NotRequired[List[_pyhard_shape_KinesisDataStreamDestination]],
})

_pyhard_shape_KinesisStreamingDestinationInput = TypedDict('_pyhard_shape_KinesisStreamingDestinationInput', {
    'TableName': str,
    'StreamArn': str,
})

_pyhard_shape_KinesisStreamingDestinationOutput = TypedDict('_pyhard_shape_KinesisStreamingDestinationOutput', {
    'TableName': NotRequired[str],
})

def _pyhard_call_dynamodb_ListTables(*, region_name: str, params: _pyhard_shape_ListTablesInput) -> _pyhard_shape_ListTablesOutput:
    ...

def _pyhard_call_dynamodb_DescribeKinesisStreamingDestination(*, region_name: str, params: _pyhard_shape_DescribeKinesisStreamingDestinationInput) -> _pyhard_shape_DescribeKinesisStreamingDestinationOutput:
    ...

def _pyhard_call_dynamodb_DisableKinesisStreamingDestination(*, region_name: str, params: _pyhard_shape_KinesisStreamingDestinationInput) -> _pyhard_shape_KinesisStreamingDestinationOutput:
    ...
