# The helper only raises, and its call is the source of a comprehension's second for clause: once it is
# inlined, nothing reaches that clause, so the stage refuses the script.
def items(x):
    raise ValueError()

def main():
    try:
        return {y: True for x in [1] for y in items(x)}
    except ValueError:
        return {}

main()
