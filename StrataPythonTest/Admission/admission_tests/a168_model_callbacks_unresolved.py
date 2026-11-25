# A call or a write that the rules don't resolve to a model, e.g. through a parameter that may hold
# an instance of a model class (a168_model_callbacks_unresolved.specs), may hand the library a
# program callable: the verdict lists model-callbacks as unchecked for the module.
import lib


def progress(n: int) -> None:
    print(n)


def main(job: lib.Job) -> int:
    job.on_done = progress
    return job.run(progress)
