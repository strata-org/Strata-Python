# strata-args: --check-mode bugFinding --check-level full
import test_helper


def main():
    # The runtime helper's checks are reported at each call site, one line per call.
    # Should succeed
    test_helper.procedure("foo")

    # Should error
    test_helper.procedure("Foo")

if __name__ == "__main__":
    main()
