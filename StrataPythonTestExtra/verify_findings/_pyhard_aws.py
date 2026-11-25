# The generated module of the demo's first draft, as the runtime's command writes it.
from typing import Any, Dict, List, NotRequired, Optional, Required, TypedDict, Union

_pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationInput = TypedDict('_pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationInput', {
    'TableName': Required[str],
})
_pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationOutput = TypedDict('_pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationOutput', {
    'TableName': NotRequired[str],
    'KinesisDataStreamDestinations': NotRequired[List['_pyhard_shape_dynamodb_KinesisDataStreamDestination']],
})
_pyhard_shape_dynamodb_EnableKinesisStreamingConfiguration = TypedDict('_pyhard_shape_dynamodb_EnableKinesisStreamingConfiguration', {
    'ApproximateCreationDateTimePrecision': NotRequired[str],
})
_pyhard_shape_dynamodb_KinesisDataStreamDestination = TypedDict('_pyhard_shape_dynamodb_KinesisDataStreamDestination', {
    'StreamArn': NotRequired[str],
    'DestinationStatus': NotRequired[str],
    'DestinationStatusDescription': NotRequired[str],
    'ApproximateCreationDateTimePrecision': NotRequired[str],
})
_pyhard_shape_dynamodb_KinesisStreamingDestinationInput = TypedDict('_pyhard_shape_dynamodb_KinesisStreamingDestinationInput', {
    'TableName': Required[str],
    'StreamArn': Required[str],
    'EnableKinesisStreamingConfiguration': NotRequired['_pyhard_shape_dynamodb_EnableKinesisStreamingConfiguration'],
})
_pyhard_shape_dynamodb_KinesisStreamingDestinationOutput = TypedDict('_pyhard_shape_dynamodb_KinesisStreamingDestinationOutput', {
    'TableName': NotRequired[str],
    'StreamArn': NotRequired[str],
    'DestinationStatus': NotRequired[str],
    'EnableKinesisStreamingConfiguration': NotRequired['_pyhard_shape_dynamodb_EnableKinesisStreamingConfiguration'],
})
_pyhard_shape_dynamodb_ListTablesInput = TypedDict('_pyhard_shape_dynamodb_ListTablesInput', {
    'ExclusiveStartTableName': NotRequired[str],
    'Limit': NotRequired[float],
})
_pyhard_shape_dynamodb_ListTablesOutput = TypedDict('_pyhard_shape_dynamodb_ListTablesOutput', {
    'TableNames': NotRequired[List[str]],
    'LastEvaluatedTableName': NotRequired[str],
})
_pyhard_shape_ec2_DescribeRegionsRequest = TypedDict('_pyhard_shape_ec2_DescribeRegionsRequest', {
    'RegionNames': NotRequired[List[str]],
    'AllRegions': NotRequired[bool],
    'DryRun': NotRequired[bool],
    'Filters': NotRequired[List['_pyhard_shape_ec2_Filter']],
})
_pyhard_shape_ec2_DescribeRegionsResult = TypedDict('_pyhard_shape_ec2_DescribeRegionsResult', {
    'Regions': NotRequired[List['_pyhard_shape_ec2_Region']],
})
_pyhard_shape_ec2_Filter = TypedDict('_pyhard_shape_ec2_Filter', {
    'Name': NotRequired[str],
    'Values': NotRequired[List[str]],
})
_pyhard_shape_ec2_Region = TypedDict('_pyhard_shape_ec2_Region', {
    'OptInStatus': NotRequired[str],
    'Geography': NotRequired[List['_pyhard_shape_ec2_RegionGeography']],
    'RegionName': NotRequired[str],
    'Endpoint': NotRequired[str],
})
_pyhard_shape_ec2_RegionGeography = TypedDict('_pyhard_shape_ec2_RegionGeography', {
    'Name': NotRequired[str],
})


@admit_raise(lambda exc: isinstance(exc, Exception))
def _pyhard_call_dynamodb_DescribeKinesisStreamingDestination(*, region_name: str, params: _pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationInput) -> _pyhard_shape_dynamodb_DescribeKinesisStreamingDestinationOutput:
    ...


@admit_raise(lambda exc: isinstance(exc, Exception))
def _pyhard_call_dynamodb_DisableKinesisStreamingDestination(*, region_name: str, params: _pyhard_shape_dynamodb_KinesisStreamingDestinationInput) -> _pyhard_shape_dynamodb_KinesisStreamingDestinationOutput:
    assert False, 'read-only: dynamodb.DisableKinesisStreamingDestination may change the account: dynamodb:DisableKinesisStreamingDestination is a Write action'


@admit_raise(lambda exc: isinstance(exc, Exception))
def _pyhard_call_dynamodb_ListTables(*, region_name: str, params: _pyhard_shape_dynamodb_ListTablesInput) -> _pyhard_shape_dynamodb_ListTablesOutput:
    if 'Limit' in params:
        assert params['Limit'] >= 1, 'no-exception-escapes: Limit must be at least 1 (dynamodb.ListTables)'
        assert params['Limit'] <= 100, 'no-exception-escapes: Limit must be at most 100 (dynamodb.ListTables)'
    assert 'Limit' in params and isinstance(params['Limit'], int) and not isinstance(params['Limit'], bool) and params['Limit'] >= 1 and params['Limit'] <= 100, "complete-listings: every dynamodb.ListTables call must pass params['Limit'], an int from 1 to 100, so that it returns one page"


@admit_raise(lambda exc: isinstance(exc, Exception))
def _pyhard_call_ec2_DescribeRegions(*, region_name: str, params: _pyhard_shape_ec2_DescribeRegionsRequest) -> _pyhard_shape_ec2_DescribeRegionsResult:
    ...


@admit_raise(lambda exc: False)
def _pyhard_read_dynamodb_ListTables_TableNames(page: _pyhard_shape_dynamodb_ListTablesOutput) -> List[str]:
    assert 'LastEvaluatedTableName' not in page and 'TableNames' in page, "complete-listings: a dynamodb.ListTables answer's TableNames is read only when the answer has TableNames and no LastEvaluatedTableName"
