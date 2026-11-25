# A dict of scalars that the program built and passes by name at a schema-closed parameter
# (a171_model_dict_reads.specs) may be read anywhere, also in a lambda, by pure reads whose values
# go nowhere else: an iteration, `in`, a subscript load, and calls of keys, values, items and get,
# also in a generator expression that all consumes at once. A TypedDict's NotRequired members take
# any value of their type.
import lib


def main(name: str) -> None:
    failed = {}
    read_tables = {}
    streaming = {}
    check = lambda: all(isinstance(kv, tuple) for kv in failed.items()) and "x" not in failed
    for region in ["us-east-1", "eu-west-1"]:
        n = lib.call(region, {"TableName": region, "Limit": 100, "Start": name})
        if n > 0:
            read_tables[region] = True
        else:
            failed[region] = True
        if region in streaming or failed.get(region):
            streaming[region] = False
    for k in failed.keys():
        if failed[k] and check():
            print(len(failed))
    lib.report(read_tables, failed, streaming)
