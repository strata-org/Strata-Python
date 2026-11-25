# getattr with a literal name reads that attribute, whatever the call's later arguments: the list
# doesn't hold int.bit_count, so its read is rejected (unmodelled-member), here and in starred.py,
# where the calls end with an empty *[]. The list holds list.copy, so that read is admitted in both.
print(getattr(1, "bit_count"))
print(getattr([1], "copy"))
