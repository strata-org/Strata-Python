# A helper whose default, a dict, is made once when the helper is defined: refused.
def fresh(x, d={}):
    return d

def main():
    ds = [fresh(x) for x in ["a", "b"]]
    ds[0]["k"] = True
    print("k" in ds[1])

main()
