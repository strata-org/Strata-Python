from dataclasses import dataclass
from demo_task import report

@dataclass(frozen=True)
class P:
    x: int

def main():
    s = str(P(1))
    report({}, {}, {})

main()
