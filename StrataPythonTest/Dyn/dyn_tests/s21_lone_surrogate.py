# Test: a str literal with a lone surrogate, which the exporter writes with its code points and
# the translator rejects (the model's str is a Lean String, which can't hold it)
x = "\udc80" == "\\udc80"
