# A list that an outer for clause makes, changed by the inner clause's filter: refused.
def main():
    print([len(acc) for r in [1] for acc in [[]] for n in [1, 2, 3] if acc.append(n) is None])

main()
