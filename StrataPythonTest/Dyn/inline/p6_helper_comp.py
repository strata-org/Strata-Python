# A helper with a comprehension of its own, like table_names: inlined, and the comprehension's own returns stay
# as they are.
def h(page):
    try:
        names = page["TableNames"]
    except KeyError:
        return None
    return [n for n in names]

def main():
    print("report", h({"TableNames": ["a", "b"]}))

main()
