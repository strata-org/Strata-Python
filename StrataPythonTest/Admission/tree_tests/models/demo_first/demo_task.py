# The task model of the AWS scripts: the functions through which a script reports its answer.
from typing import Dict

def report(read_tables: Dict[str, bool], failed: Dict[str, bool], streaming: Dict[str, bool]) -> None:
    ...

def report_unavailable() -> None:
    ...
