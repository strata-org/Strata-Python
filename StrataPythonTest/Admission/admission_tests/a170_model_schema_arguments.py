# A schema-closed parameter, whose declared type the IR's requires clause tests at every depth,
# takes more than constants (a170_model_schema_arguments.specs): a TypedDict display with literal,
# declared keys and values of any kind at its str members, and a list[str] that the program built
# and passes by name, which it writes only before the call and outside the loops around it, and
# reads elsewhere only in isinstance and len, also inside a lambda.
import lib


def main() -> None:
    total = 0
    failed = []
    streaming = []
    check = lambda: isinstance(failed, list) and isinstance(streaming, list)
    for region in ["us-east-1", "eu-west-1"]:
        try:
            n = lib.call(region, {"TableName": region})
            more = lib.call(region_name=region, params={"TableName": region, "ExclusiveStartTableName": region + "x"})
        except Exception:
            failed.append(region)
            continue
        total += n + more
        streaming += [region]
    if len(failed) > 0 and check():
        print(len(streaming))
    lib.report(total, failed, streaming)


main()
