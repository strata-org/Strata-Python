# main's __annotations__ written by the module body, with no annotated def: refused as an attribute
# write.
def main():
    xs = [1, 2]
    print([x for x in xs])

main.__annotations__ = {}
main()
