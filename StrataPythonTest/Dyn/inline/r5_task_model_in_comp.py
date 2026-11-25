# A task model function called inside a comprehension: refused, since only the AWS model functions may be
# called there.
from demo_task import report

def main():
    flags = {"a": True}
    out = [report(flags, {}, {}) for _ in [0]]
    print(flags["a"])

main()
