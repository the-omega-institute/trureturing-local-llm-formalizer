//! Contract for the zero-model, supplied-candidate CLI with --zero-axioms.
//! The Python test reads the same cases and exercises the real receipt writer and
//! exit code with controlled Lean process results. The compiler binds both sources.
use vstd::prelude::*;

verus! {

spec fn accepted(exit: int, audit: int) -> bool {
    exit == 0 && audit == 1
}

spec fn candidate_exit(guarded_exit: int, guarded_audit: int, replay_exit: int, replay_audit: int) -> int {
    if accepted(guarded_exit, guarded_audit) && accepted(replay_exit, replay_audit) { 0 } else { 1 }
}

// Audit tokens used here are 0 for missing, 1 for empty, and 2 for forbidden.
proof fn example_outcomes() {
    assert(candidate_exit(0, 1, 0, 1) == 0);
    assert(candidate_exit(1, 0, 0, 1) == 1);
    assert(candidate_exit(0, 0, 0, 1) == 1);
    assert(candidate_exit(0, 2, 0, 1) == 1);
    assert(candidate_exit(0, 1, 1, 0) == 1);
}

pub fn checked_cases() -> (fixture: &'static str)
    ensures fixture@ == "case\tlean_exit\taudit\texit\naccepted\t0\tempty\t0\ncompile_error\t1\tmissing\t1\nwrong_declaration\t0\tmissing\t1\nforbidden_axiom\t0\tforbidden\t1\nreplay_error\t1\tmissing\t1\n"@,
{
    include_str!("formalizer_cases.tsv")
}

pub fn checked_sources() -> (&'static str, &'static str) {
    (include_str!("../skills/local-lean-formalize/scripts/formalize.py"),
     include_str!("check_formalizer.py"))
}

}
