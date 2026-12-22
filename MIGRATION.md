# SJAS migration, 2026-12-22

The destination starts at jpt4/nachlass `aab4d4f`. Two Git subtree splits
retain the histories of the former `nachlass/` directory at the new root.
Split commits have new IDs. Source IDs in historical records refer to the old repositories.

| Source in jpt4/sjas | Split tip | Material |
| --- | --- | --- |
| `sjas-codification` 303ba2d034e2665aaaa4d666586d367a3cebe5c8 | d3078a3 | Codification through D85, Refinement register, papers, scans and concordance |
| `research/affine-dual-code` 416b36afdcd1c0e2d48cf785442bdaa6ed64cdff | 03f0bc1 | Later R4 texts, P5 hypotheses, design records, statement audit and ADRs through 0012 |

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

Executable projects remain upstream. The Refinement links to source objects
at 416b36a. Its historical talk of the repository root can refer to jpt4/sjas.
Two test-run records and the p2-strength abstract-machine proposal cited by
ADRs 0006 and 0008 were absent there. These references are marked locally.
No source branches were deleted or rewritten.
