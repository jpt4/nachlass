# Extraction: Willard2020-LFCS

> Tier A extraction (component C9), recorded as a **variant witness** against
> [`willard2020.md`](willard2020.md). **It is not a subset of the arXiv paper**
> — see §3, which is the reason this record exists at all.
> **Anchoring**: PDF page *n* = printed page *n + 267* (PDF 16 = printed 283).
> Anchors below are **PDF** pages.

## 1. Identity and witness

| Field | Value |
| --- | --- |
| Corpus key | `Willard2020-LFCS` |
| Title | On the Tender Line Separating Generalizations and Boundary-Case Exceptions for the Second Incompleteness Theorem under Semantic Tableaux Deduction |
| Venue | LFCS 2020, Springer LNCS **11972**, pp. 268–286 (conference 4–7 January 2020) |
| Witness | `papers/willard2020_tender_line_lfcs2020_lncs11972_chapter.pdf` (19 pp.), extracted from `..._volume.pdf` |
| Relation | The **initial 19-page draft** of `Willard2020` (arXiv:2006.01057v1), per that paper's p. 20 and its ref. [57] |

## 2. Item correspondence with `Willard2020`

| `Willard2020-LFCS` | `Willard2020` |
| --- | --- |
| Definition 1 (Self-Justifying GenAC) | Definition 3.2 |
| Example 2 (`SelfRef(α,D)`) | Example 3.3 |
| Definition 2 (Type-M/A/S/NS) | Definition 3.4 |
| Remark 1 (Theorem ++) | Remark 3.5 |
| Remark 2 (other evasion routes) | Remark 3.6 |
| Definition 3 (Consistency Preserving) | Definition 4.3 |
| **Theorem 1** (`IS_{Tab-1}`, `IS_{Tab}` preserving) | Theorem 4.4 |
| **Theorem 2** (`IS_{Xtab}` fails) | Theorem 4.5 |
| Example 3 (`IS^M_{Tab}`) | Example 5.1 |
| Appendix A (tableau definition) | Appendix |
| **Appendix B, Definition 4, Theorem 3** | **absent** |
| *(absent)* | §2 Gödel/Hilbert history; §7 Z-enrichment; §8 Res/Xres; §9 Ironic Events |

## 3. What the expansion dropped — the reason this is not a mere variant

`Willard2020` is longer, but it **omits** the LFCS chapter's Appendix B, which
carries the only explanation in the corpus of *how* statement ⊙ reaches
Hájek–Pudlák's definable-cut machinery. Specifically:

**Regular axiom basis** (p. 16): α presumes all U-Grounding operations
(including Addition and Doubling) total; proves all true `Δ*₀` sentences and is
consistent; and proves a `Π*₁` theorem giving addition and multiplication, as
3-way relations, their usual associative, commutative, distributive and
identity-operator properties.

**The ω-hierarchy** (image-verified, p. 16):

```
ω₀(x) = x²          ω_{j+1}(x) = 2^{ω_j(2·Log₂(x+1))}
Printed claim (second inequality fails):  ω_{j+1}(x) > ω_j(x)   and   ω₁(x) ≥ x^x
```

**Editorial check, 2026-12-22.** On PDF p. 16 (printed 283), substituting
x = 63 yields ω₁(63) = 2^144, less than 63^63. The image confirms the
printing, not the implication. See D82. Theorem 3 remains stated-only.

Since `L*` admits no function symbol growing as fast as multiplication, the
`ω_j` are not primitives; a `Δ*₀` formula `ψ_j(x,y)` capturing
`ψ_j(x,y) ⇔ ω_j(x) = y` on the standard numbers is built by Hájek–Pudlák's
techniques (Eq. 10).

**Definition 4 — Locally-J-Closed.** `Φ(x)` is Locally-J-Closed relative to α
iff α proves **(A)** `Φ(0)`, `Φ(1)`, `Φ(2)`; **(B)** closure under the growth
operation `ω_j`, i.e. `∀x∀y {[ψ_j(x,y) ∧ Φ(x)] ⇒ Φ(y)}` (11); **(C)** downward
closure `∀x∀y<x {Φ(x) ⇒ Φ(y)}` (12).

**Editorial distinction (G42).** Equation (11) only preserves membership
given an output. The local totality used in `Willard2001` Appendix A
requires existence too. See D32 and the [follow-up](../review/lfcs-growth.txt).
The [independent reconstruction](../../refinement/local-totality/README.txt)
tracks the different arithmetic assumptions. If the formula for (10)
can be chosen freely, [local totality is attainable](../../refinement/local-totality/representations.txt)
even with very few arithmetic assumptions. That formula can stop
growing where arithmetic checks fail (O104).

**Theorem 3** (p. 16): for each consistent **regular** axiom basis α and each
fixed `J ≥ 1`, there is a formula `Φ(x)` that α can prove Locally-J-Closed.

> Due to a lack of page space, a formal proof of Theorem 3 will be **postponed
> until a longer version of this article**.

**Source status and logical status.** The always-true Φ(x) given by x = x
satisfies all three clauses. This editorial observation proves the literal
existence claim and leaves the application to Xtab open. The arXiv paper
omits Theorem 3. Whether the promised proof appears in `Willard2021`
remains unknown (D37, G1).

**Why Theorems 1 and 2 diverge** (p. 17) — the passage `Willard2020` has no
counterpart for:

> the needed diagonalization for producing Theorem 2's variations of the Second
> Incompleteness Effect become feasible **only when `IS_{Xtab}(β)`'s Linear-Sum
> Effect is applied to the intermediate results produced by its possible derived
> theorems** (which include the formalisms that are illustrated by lines (11)
> and (12)). On the other hand, no such similar types of nicely compressed
> constructed proofs are available under Theorem 1's `IS_{Tab-1}(β)` formalism
> (because all instances of the Law of Excluded Middle are excluded by it from
> becoming logical axioms).

with footnote 7 adding that **only "Locally 1-Closure" is needed** to show
`IS_{Xtab}(β)` cannot be self-justifying.

The chapter sketches a path from the Linear-Sum Effect through (11)–(12)
to diagonalization. The required internal proof transformations are not
derived there. See **O48**, **O102**, **G42**.

**Quantifiers in Theorem 2 (editorial).** Definition 3 on p. 276
makes one sound input with inconsistent image sufficient for failure
of preservation. The second clause of Theorem 2 on p. 277 applies to
every input proving the indicated laws. See the [independent test](../../refinement/local-totality/fixed-basis.txt)
for an interpretation of the permitted F and proof tests on which
these have different truth values. **O105**.

## 4. Provenance corroboration

- The Acknowledgment (p. 15) thanks **only Seth Chaiken**. `Willard2020`'s
  thanks **Seth Chaiken and James P. Torre, IV**.
- Theorem 1 here reads "the `IS_{Tab-1}(•)` and `IS_{Tab}(•)` **mapping are**
  consistency preserving" — the exact plural disagreement flagged at item 24 of
  `prose/willard2020draftreview.txt`, and corrected to "mappings are" in the
  arXiv version.

Both confirm the timeline recorded as D28: LFCS chapter (Jan 2020, uncorrected)
→ manuscript reviewed by jpt4 (May 2020) → arXiv v1 (Jun 2020, corrected, with
the added acknowledgment).

## 5. Errata

1. "mapping are" (Theorem 1) and "fails to be consistency-preserving mappings"
   (Theorem 2) — corrected in the arXiv version.
2. ~~Appendix A's rules 5 and 6 are transposed relative to `Willard2020`'s
   Appendix.~~ **Withdrawn 2026-09-01 (Q25): the claim is false.** Both
   appendices order the rules identically — rule 5 is `∀v Υ(v) ⟹ Υ(t)` and
   rule 6 is `∃v Υ(v) ⟹ Υ(p)` in the LFCS chapter (p. 15 / printed 282) *and*
   in `Willard2020` (PDF p. 24 / printed 23). Both were image-verified. The
   only difference is wording: the chapter says "In our year-2005 article [49],
   we thus applied Rules 5 and 6 to derive the following further hybrid rules",
   where `Willard2020` says "Therefore, Rules 5 and 6 imply the following
   hybrid rules". The hybrid rules **a** and **b** are identical in both.

## 6. Saturation record

| Pass | Date | Method | New items |
| --- | --- | --- | --- |
| 1 | 2026-08-26 | Item sweep across all 19 pp.; full read of Appendices A–B | 16 numbered items, 3 of them absent from `Willard2020` |
| 2 | 2026-08-26 | Visual control pass, p. 16 | 0 new; confirmed `ω₀(x) = x²`, `ω_{j+1}(x) = 2^{ω_j(2·Log₂(x+1))}`, `ω₁(x) ≥ x^x`, and Definition 4's three clauses |

| 3 | 2026-08-27 | Completion read of pp. 1–14 | 1 new item (**Example 1**); one earlier claim corrected |

**Coverage complete** (pp. 1–19). Zero-new-items re-pass **not yet run**.

### Corrected at the 2026-08-27 completion read

The C9 record claimed the **Declarative Exceptions / Infinite-Ranged
Exceptions** distinction was present here and absent from `Willard2020`. That
was wrong — it is on `Willard2020` pp. 2–3, which had not been read. Both papers
carry it, and it is the corpus's only direct engagement with the
Artemov/Beklemishev line.

Real deltas: the LFCS chapter dates Sacks's recollection to **1961–1962** where
`Willard2020` leaves it undated, and says Gödel "published fewer than 85 pages"
against "only about 85 pages". Conversely the arXiv version **adds** to footnote
4/5 the sentence "we humans believe PA is consistent, and we can use this fact
to confirm that `IS_{Tab-1}(PA)` is BOTH consistent and able to verify its
self-consistency" — so the epistemic gloss recorded at C8 is an arXiv-era
addition. Erratum 2 of [`willard2020.md`](willard2020.md) (`2^{n+1}` for
`2ⁿ + 1`) is **inherited from this chapter**, not introduced in the expansion.

## M1 exclusions

| Label | Reason |
| --- | --- |
| Definition 1 | Variant of Willard2020 Definition 3.2; recorded under the journal key rather than duplicated |
| Definition 2 | Variant of Willard2020 Definition 3.4; recorded under the journal key rather than duplicated |
| Definition 3 | Variant of Willard2020 Definition 4.3; recorded under the journal key rather than duplicated |
| Example 2 | Variant of Willard2020 Example 3.3; recorded under the journal key rather than duplicated |
| Example 3 | Variant of Willard2020 Example 5.1; recorded under the journal key rather than duplicated |
| Remark * | Starred remark display label |
| Remark 1 | Variant of Willard2020 Remark 3.5; recorded under the journal key rather than duplicated |
| Remark 2 | Variant of Willard2020 Remark 3.6; recorded under the journal key rather than duplicated |
| Theorem 1 | Variant of Willard2020 Theorem 4.4; recorded under the journal key rather than duplicated |
| Theorem 2 | Variant of Willard2020 Theorem 4.5; recorded under the journal key rather than duplicated |
