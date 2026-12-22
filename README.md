# Dan E. Willard’s Nachlass

Start with the [bibliography](paperlist), the [public papers](papers/README.md)
and the [catalogue of collected materials](collected_dew_materials/README.md).
The [original drafts and talks](raw_material/) are an additional archive.
The [synthesis proposal](prose/sjas_synthesis.txt) motivates two projects.

1. **[Codification](codification/README.md)** reconstructs Willard’s systems.
   Read the [unified statement](codification/codified-sjas.md) alongside the
   [matrix](codification/concordance/result-matrix.md), [variants](codification/concordance/axes.md)
   and [unresolved questions](codification/registry/gaps.md). Each result has
   a [source and proof status](codification/registry/results.md).
   The [correctness review](codification/review/2026-12-22.md) identifies
   corrected claims and the pages checked.
2. **[Refinement](refinement/ADR-0002-refinement-charter.md)** develops a
   presentation that can depart from Willard. Start with the [refined statement](refinement/refined-sjas.md),
   [Lawvere treatment](refinement/lawvere-sjas.md) and [verification record](refinement/VERIFICATION.md).
   The [certificate calculus](refinement/R4-certificate-calculus.md) and
   [metatheory](refinement/R4-metatheory.md) have a separate [formalization audit](docs-statement-audit.md).

## Checking the collection

From the repository root, run the following commands with Bash, Python 3,
GNU command-line tools and Poppler installed. Run the mutation tests in a
disposable clean checkout, separately from the audit. They edit and restore files.

```sh
sha256sum -c --quiet papers/SHA256SUMS works-citing-dew/SHA256SUMS lit/SHA256SUMS
(cd collected_dew_materials && sha256sum -c --quiet SHA256SUMS)
(cd refinement/lit && sha256sum -c --quiet SHA256SUMS)
bash codification/audit.sh
bash codification/audit-tests.sh
```

A passing audit checks the records. Mathematical claims require the original
page images. See the [charter](codification/ADR-0001-codification-charter.md),
[research log](LOG.md) and [migration notes](MIGRATION.md).
