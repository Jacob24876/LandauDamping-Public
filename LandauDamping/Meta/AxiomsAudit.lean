import LandauDamping.Meta.AxiomsAudit.GlobalData


/-!
# Axiom audit — the headline results

`#print axioms` on every headline result the project has committed to, so that the axiom claim is
**re-checked by a build** rather than by a note in a commit message. Each line must print exactly

    depends on axioms: [propext, Classical.choice, Quot.sound]

Anything else — in particular a `sorryAx` — is a failure, and it is a failure the ordinary build
will not catch: `sorry` in a *dependency* leaves the depending theorem compiling green, with only
this audit and `check_no_sorry.py` standing between that and a false claim.

## How to check it

```bash
python scripts/check_axioms.py          # the gate; CI runs this
lake build LandauDamping.Meta.AxiomsAudit   # just surfaces the lines in the log
```

**Building this module is not a gate.** `#print axioms` emits an *info* message, so the build exits
0 even when a line reads `depends on axioms: [sorryAx]`. `scripts/check_axioms.py` parses the
reported sets and fails on anything outside the allowed three — and fails, too, if a name listed
here goes unreported, so deleting a line cannot quietly shrink the audit.

**This module is deliberately not imported by `LandauDamping/All.lean`**: one info message per line
would be a dozen lines of noise on every build of the project. It is a standalone target.

## What is in scope

The results a downstream consumer or a reader of the papers would cite — not every public
declaration. As of the Stage-7 close that is twenty-five: two Echo capstones, two Volterra
uniqueness-transfer results, the nine `FieldTrace` deliverables, and the twelve
regularized-VP results below. **Add a line here in the same
commit as any new headline result**, per `CONTRIBUTING.md`.

Since Stage 8 each of those twenty-five is audited **twice** — once at the proving name and
once at its `LandauDamping.Book.main_…` alias. The second pass is what would catch a public
alias repointed at a different theorem, so the audit covers the surface a reader cites and
not only the internals. Fifty lines, same twenty-five results.

**P07 is the first entry audited at the proving name only**, and deliberately: its two
headlines are listed below, but `Book/MainResults.lean` does not alias them yet (no consumer
— `P09` does not exist — and two `lem:P07-identity` rows are `partial` pending
`MATH-P07-normseam`). The pairing is a convention, not an invariant, and the reason to
break it here is that the alternative is worse: leaving a formalized headline off the
*listed* set is exactly the quiet shrinking of the audit that this file's second check
exists to prevent, and it would have shrunk it by the largest single addition to the repo
since Stage 7. So the audit leads the public surface rather than trailing it. When the
alias lands, add the two `main_…` lines and this paragraph goes away.

Adding a line is cheap and the file is fast (it only elaborates the imports, which are cached), so
the bar for inclusion should stay low.
-/

/-!
## The split, and where each line now lives (`DEC-P23-audit-file-split`, GATE P23-D branch (D-i))

This module is a **zero-declaration re-export shell**. It carries no `#print axioms` line of its
own; importing it pulls in all three parts, in dependency order:

    Meta/AxiomsAudit/Core.lean        Phase 4, P07-P11, the Leibniz rule, P13/P14, the aliases
    Meta/AxiomsAudit/Limit.lean       P15, P15a, P16, P17, P18, P19, P20, P20b, P21, R5-R8
    Meta/AxiomsAudit/GlobalData.lean  P22 and P23 - the `GlobalData` assembly and its headline

`Core` carries the ambient imports; `Limit` imports `Core` and adds the `LandauDamping.Limit.*`
ones; `GlobalData` imports `Limit` and adds the `LandauDamping.Limit.GlobalData.*` ones. So every
name probed anywhere is in scope in the part that probes it, and a later packet adds its line to
the part its module belongs to.

**Why the split.** The single file had reached 2 281 lines against `scripts/check_file_sizes.py`'s
1 500-line hard cap, registered as `HYG-axioms-audit-hard-cap` and deferred three times. P23 adds
a further block, so the fourth deferral was declined.

⚠ **This shell must not get a module page.** `scripts/formalization_index.py check` fails a page
whose source declares nothing, while `coverage` is happy either way; the two gates disagree and
`check` wins (`AGENTS.md`, known issues). The layer-level record is this docstring.

⚠ **`scripts/check_axioms.py` reads the three parts, not this file.** A `#print axioms` line added
to this shell would be invisible to the gate's *expected-name* enumeration only if the script were
not pointed here — it is pointed at the three parts, and this file has no lines, so keep it that
way.
-/
