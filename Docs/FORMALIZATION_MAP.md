# Formalization Map

Stable entrypoint to this repo's queryable index. **Query the index before building new
infrastructure** — and check `AnalysisBase`'s index too, since the reusable analysis layer lives
there, not here.

```bash
python scripts/formalization_index.py search "<query>"
python scripts/formalization_index.py lookup-declaration <name>
python scripts/formalization_index.py lookup-module LandauDamping/<Path>/<File>.lean
python scripts/formalization_index.py lookup-import LandauDamping.<Path>.<File>
python scripts/formalization_index.py lookup-label "Lemma 4.2"   # paper label → Lean declaration
python scripts/formalization_index.py divergences                # where Lean is narrower than the paper
python scripts/formalization_index.py tags
```

- Area router: [`Docs/formalization_map/areas/`](formalization_map/areas/)
- Per-module pages: [`Docs/formalization_map/modules/`](formalization_map/modules/)
- Schema & conventions: [`Docs/formalization_map/README.md`](formalization_map/README.md)
- Source registry: [`Docs/formalization_map/sources.txt`](formalization_map/sources.txt)
- Paper ↔ Lean correspondence (generated): [`Docs/formalization_map/generated/CORRESPONDENCE.md`](formalization_map/generated/CORRESPONDENCE.md)
  and [`generated/fidelity.yaml`](formalization_map/generated/fidelity.yaml)

This repo is the paper layer, so **every** module page here should carry `source:` and an
`alignment:` block naming the statements it formalizes — including a `divergence:` sentence
wherever the Lean statement is narrower than the manuscript's. That record is what
`CORRESPONDENCE.md` and `fidelity.yaml` are generated from; nothing else maintains them.

When you add a declaration, add/update its module page under
`Docs/formalization_map/modules/`, then:

```bash
python scripts/formalization_index.py rebuild
python scripts/formalization_index.py check
```
