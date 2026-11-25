# A dict made in a loop: the pair of the first one gets the write into it after the loop.
pvs = {"z": 0}.items()
keep = {"z": 0}
for i in range(2):
    e = {"k": 1}
    if i == 0:
        pvs = e.items()
        keep = e
    else:
        e["k"] = "s"
keep["k"] = "s"
for p in pvs:
    out = p[1]
