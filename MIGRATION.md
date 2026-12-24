# SJAS migration, 2026-12-22

The destination starts at jpt4/nachlass `aab4d4f`. Three Git subtree splits
retain the histories of the former `nachlass/` directory at the new root.
Split commits have new IDs. Source IDs in historical records refer to the old repositories.

| Source in jpt4/sjas | Split tip | Material |
| --- | --- | --- |
| `sjas-codification` 303ba2d034e2665aaaa4d666586d367a3cebe5c8 | d3078a3 | Codification through D85, Refinement register, papers, scans and concordance |
| `research/affine-dual-code` 416b36afdcd1c0e2d48cf785442bdaa6ed64cdff | 03f0bc1 | Later R4 texts, P5 hypotheses, design records, statement audit and ADRs through 0012 |
| `adr-0008-extraction` 09b80ca8cc2fa1c7562cc3b4444c4fddcb9fe678 | 8d4571e | ADR-0008 implementation record and its 23 log entries of 16–17 October (added 2026-12-24 UTC) |

The expanded paperlist supersedes the earlier list in Git history. Both log
tails survive, in branch order. Historical paths beginning with `nachlass/`
start at this repository root. The original raw material and personal effects
remain. Two identical Ganea files had a basename too long for the local
filesystem. Their single [copy](works-citing-dew/Ganea_M_2015/romanian-studies.pdf)
has the original Git blob dcbf27f79326253e87d5489fbd0451eaed427a4c.
The two paper aliases point into the local [supporting literature](lit/).
The Yanofsky book and KGC proceedings have shorter filenames. These files and
the three prose records were taken from 303ba2d.

The [apparatus survey](codification/review/2026-07-27-willard-deductive-apparatus-survey.md)
is an unchanged comparison document from autarkenterprises/proflog
`a7af9f77c8e8137daa56bae99831a5757211ef10`, path
`docs/interdev/2026-07-27-willard-deductive-apparatus-survey.md`.
Neither Proflog checkout contained a separate Codification or Refinement.
The affine-tree design and ADR named in §10.5 were not found in the available
histories. The [2005 fidelity check](codification/extraction/willard2005-fidelity-check.md)
preserves the secondary comparison.

Executable projects remain upstream, with one exception. [LOG.md](LOG.md)
links to ten notes under `docs/log/` and to the small Prolog checker
`code/tabt/`. Those files and the checker's README were copied from 416b36a
to the same paths here. In three of the notes, links into the former
`nachlass/` directory were rewritten. The other copies are byte-identical.

The Refinement links to source objects at 416b36a, and ADR-0008's
implementation record to 09b80ca. Its historical talk of the repository root can refer to jpt4/sjas.
At 416b36a two test-run records and the p2-strength abstract-machine proposal
cited by ADRs 0006 and 0008 were absent. The code-generation issue file was
later found at 09b80ca and is linked there. The other references are marked
locally. No source branches were deleted or rewritten.

In both jpt4/nachlass `main` and jpt4/sjas `master`, filenames above 143 bytes
were shortened on 2026-12-24 UTC. Encrypted home directories reject longer
names, and git had aborted both checkouts. Other jpt4/sjas branches still have
the 71 long names. The new names are:

| Old name | New name |
| --- | --- |
| Yanofsky book, KGC proceedings, Ganea collection | `yanofsky2022.pdf`, `kgc1993.djvu`, `Ganea_M_2015/romanian-studies.pdf`, as used here |
| Saved Brown-Palsberg question and its resource folder (jpt4/sjas only) | `type theory - Brown-Palsberg self-interpreter - TCS Stack Exchange` |
