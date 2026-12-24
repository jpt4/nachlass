# The Codified SJAS

*A single mature statement of Dan Willard's Self-Justifying Axiom Systems,
1993–2021.*

> **Status.** Revised draft, 2026-12-22. The [correctness review](review/2026-12-22.md)
> records the source checks and unresolved issues after C16.

---

## How to read this document

Willard published on self-justifying axiom systems for nearly thirty years,
across roughly twenty papers and six hundred pages. The papers overlap heavily
but are **not coincident**: the same system appears under five names, the same
device under ten, and the same word — "cut" — means two unrelated things. This
document states the subject once.

**What the systems have in common.** Fix a language, an axiom presentation,
a deduction method and its coding, a consistency assertion, and a condition
on the input theory. The positive construction must both derive that assertion
about its own proofs and remain consistent under the stated input condition.
Changing even one coordinate can change the answer. A negative theorem rules
out the specified combination under its own hypotheses. It need not be the
logical converse of a neighbouring construction. The matrix in §8 is an index
to these conditional results.

Willard’s own caution in `Willard1993-TR` (printed p. 12) is that
“a modest change in a formalism’s definition will cause Propositions 1 thru 7
and Solovay’s Theorem to produce starkly different results”. This is why the
variants are tracked separately. Obligation **O21**.

Five conventions govern it.

**Provenance is carried, not summarised.** Every substantive claim names its
source and page. Where two papers differ, both readings are given and the
difference is sent to the drift ledger rather than resolved silently.

**Proof status is never rounded up.** A result is `full`, `sketch`, `cited`, or
`stated-only`, in the sense of `registry/results.md`. Several results that read
as settled in the literature are `sketch`, and this document says so where they
are used, not only where they are introduced.

**Willard's own limits are quoted, not paraphrased.** He was more careful about
what his results do *not* show than most of his readers have been. Those
statements appear in §1.4 and are referred back to throughout.

**Quotation is marked.** A `>` block in **quotation marks** is verbatim Willard.
A `>` block **without** quotation marks is an editorial restatement of a
numbered result in this document's own notation — faithful in substance, but
not his words. §2.4's Solovay theorem, §6.4–§6.5's Theorems and Lemmas, §6.10's
Theorems, §7.1's and §7.5's theorem statements are restatements; §1.2, §1.4, §5.3, §6.7 and §9.2
are verbatim.

**Names are frozen.** System names follow
[`concordance/genealogy.md`](concordance/genealogy.md); topic slugs and the
five axes follow [`concordance/axes.md`](concordance/axes.md).

Supporting apparatus: [`registry/`](registry/) (corpus, systems, results,
notation, coverage, gaps), [`concordance/`](concordance/) (axes, genealogy,
result matrix, replication map, drift ledger, composition obligations),
[`extraction/`](extraction/) (per-paper records).

---

## 1. Motivation and the historical arc

### 1.1 The question, and the two forms it takes

Hilbert's Second Problem asked for a consistency proof of arithmetic by
finitary means. Gödel's Theorem XI of 1931, generalised in the second edition
of Hilbert–Bernays (1939), is normally read as closing it.

`Willard2016` Remark 4.9 (p. 14) observes that the question was never one question, and
splits it:

> **Q-1** Are any axiom systems able to prove theorems verifying their own
> consistency **in a robust sense**?
>
> **Q-2** Can logic systems **"appreciate"** their own consistency in some
> **REDUCED** sense, that is diluted but not fully immaterial?

Q-1's answer is unambiguously **no** — by Gödel 1931, Hilbert–Bernays 1939, and
the Pudlák–Solovay result of §2.4. Everything in this corpus is an answer to
**Q-2**, and saying so at the outset is the most honest available framing of
the subject. It is also Willard's own. Obligation **O72**.

### 1.2 Why the question survived Gödel

Two of the principals declined to treat the matter as closed.

**Hilbert** never withdrew the justification for his programme
(`Willard2016` §2, statement `∗`):

> "Let us admit that the situation in which we presently find ourselves with
> respect to paradoxes is in the long run intolerable. Just think: in
> mathematics, this paragon of reliability and truth, the very notions and
> inferences, as everyone learns, teaches, and uses them, lead to absurdities.
> And where else would reliability and truth be found if even mathematical
> thinking fails?"

**Gödel** inserted a caveat into the 1931 paper itself (statement `∗∗`):

> "It must be expressly noted that Theorem XI represents no contradiction of
> the formalistic standpoint of Hilbert. For this standpoint presupposes only
> the existence of a consistency proof by finite means, and there might
> conceivably be finite proofs which cannot be stated in P or in …"

Gödel's biographers record that he "was cautious not to prejudge" the matter
for several years, began endorsing the theorem's generality in a 1933 lecture,
and fully embraced it after Turing.

Two independent chains of testimony report that he privately continued to
doubt its reach much later. **Gerald Sacks**, Gödel's assistant at the IAS for
a year, said in a lecture of 2 June 2014 that Gödel told him during 1961–62
that he "did not think" Hilbert's programme's goals "were erased" by the
Incompleteness Theorem, and considered it "very much alive and even more
interesting than it initially was". **Anil Nerode**, at LFCS 2020 on 7 January
2020, said he could reinforce that account, having heard **Stanley Tennenbaum**
report the same from Gödel directly.

These are recollections, not documents. Willard notes that Gödel "published
fewer than 85 pages in his life" and "never explicitly recorded, during the
second half of his life, his partial reluctance". They are presented here as
what they are. Obligation **O77**.

**A one-unit change in a reflection bound.** In `Willard2001` Theorem 3.5
(pp. 14–15, `full`), with the coding condition `Size(y) < y−1` of (13),
`ISREF(A)` proves (15) for each prenex* sentence Ψ. A Hilbert proof of Ψ
with code y gives Ψ with its unbounded universals restricted to y−1.
Remark 3.6 contrasts the bound y. The negative theorem it cites, Theorem 7.2
(p. 38, `full`), has hypotheses. For consistent α, an α-sound and α-complete
D, a Δ⁻₀ proof predicate and verification by α of all Π⁻₁ theorems of PAX,
α cannot prove (62) for every Π⁻₁ sentence. On that class (62) uses y itself.
The result concerns a whole scheme. It does not forbid every individual
instance. Obligation **O32**.

**Why simulated reals matter.** Willard argues that integer bounds of the
form `K·Max(v̄)` leave little room for number theory, whereas a bounded real
can reach roughly `R^J`. He sees room for efficiency assertions about
converging Cauchy sequences in numerical analysis. This is his motivation
(`Willard2006b`, Remarks 1–2, pp. 8–9), not a classification theorem about
either discipline. See §8.2 and obligation **O91**.

### 1.3 What this corpus is

Between 1993 and 2021 Willard constructed arithmetics that assert their own
consistency **as an axiom** and are nevertheless consistent. They evade Gödel's
Second Incompleteness Theorem not by redefining consistency but by **growth
restriction** — by being too weak to prove that some ordinary function is
total.

`Willard2020` distinguishes his results from the other known family of
exceptions. His are **Declarative Exceptions**: formalisms weak enough that the
self-referencing mechanism stays contradiction-free while still proving more
`Π₁`-like theorems than one might expect. Artemov's are **Infinite-Ranged
Exceptions**: PA generates theorems `T₁, T₂, …` each establishing the
consistency of a subset `S_i`, with `S₁ ⊂ S₂ ⊂ …` and `PA = ∪S_i`. Willard
calls the two "rigorous results that are nicely compatible with each other",
both acknowledging that G2 "will admit no full-scale exceptions".

### 1.4 The limits, in Willard's words

Four statements, from four papers, that any honest presentation must carry.

**On what self-justification buys** (`Willard2011` Remark 6.16b, p. 28) — a system
proving its consistency from its own SelfCons axiom has "essentially a
**1-line proof**", which is instinctive faith rather than proof-justification.
Obligation **O24**.

**On the absence of an ideal system** (`Willard2001` §1, printed p. 7) — Willard
lists seven criteria (I)–(VII) on which self-verifying systems can be compared,
credits the definable-cut literature with I–IV and his own systems with V–VII,
and concludes:

> "Hence, there are inherent tradeoffs that prevent a self-justifying axiom
> system from possessing all of features (I) through (VII), *simultaneously!*
> Thus, it is futile to seek an idealized form of self-verifying system, that
> combines the advantages of the many different approaches *simultaneously*.
> Each should be viewed as providing differently desirable insights."

The tail matters, and this section paraphrased rather than quoted until
2026-09-04. What is futile is a system combining all seven advantages at once —
the sentence before fixes the subject as a *hybridized formalism* "that simply
combines our methods with the prior literature" — and the plurality of
approaches is to be kept, not resolved. Obligation **O35**.

**On the programme's scope** (`Willard2016` §9):

> "All our published articles about self-justifying arithmetics have emphasized
> that evasions of the Second Incompleteness Effect rested on using arithmetics
> that were **weaker than traditional arithmetics** in, at least, some
> respects. (The Second Incompleteness Theorem's significance in refuting the
> original objectives of Hilbert's Consistency Program is thus, simply,
> **undeniable**.)"

Obligation **O65**.

**On whether the whole thing is a trick** (`Willard2016` §8, statement `###`) —
raised by Willard against himself, in a section he added late so that the
meaning of his main theorem "could not be confused":

> "Is it not **almost cheating** when an axiom system verifies its own
> consistency by using ⊕'s formalized 'I am consistent' axiom as an
> intermediate step, to verify its own consistency? After all, such a technique
> can verify its own consistency only in a **technically purely legalistic
> sense**."

His answer is Definition 8.1's **Platonic Stability**: a thinking being does
not need a sophisticated justification of its own reasoning, only a formalism
in which *presuming* its own consistency provably will not spin it into
inconsistency. Obligation **O79**.

---

## 2. Preliminaries

### 2.1 Generalized arithmetic

Following `Willard2016` §3 and `Willard2020` §3, a **generalized arithmetic**
is an ordered pair `(α, D)`:

- the **axiom basis** `α` — the proper axioms;
- the **deductive apparatus** `D` — the rules of inference together with the
  built-in logical axioms `L_D` those rules use.

Separating the two is what makes the apparatus a variable rather than a
background assumption, and it is the move on which the whole corpus depends.

### 2.2 Self-justification

`Willard2016` Definition 3.4. The pair `(α, D)` is a **self-justifying
configuration** when:

1. one of `(α, D)`'s theorems — **or possibly one of `α`'s axioms** — states
   that `D` applied to `α` produces a consistent set of theorems; and
2. the axiom system `α` **is in fact consistent**.

This document names the pair unless it specifies an existential choice
of method. The predicate changes arguments across papers (**O25**).

| Witness | Term | Subject |
| --- | --- | --- |
| `Willard1993` p. 325 | self-verifying | A system, with no separate method argument in the definition |
| `Willard2005` p. 2 | Introspectively Unified | The specified pair (α,D) |
| Same page | Self-Justifying | α, for some frequently used D making the pair introspectively unified |
| `Willard2011` printed p. 1 | Self Justifying | The specified pair (α,d) |

Clause (i)'s disjunction is not incidental. Under a cut-free apparatus, a
sentence held as an **axiom** licenses inferences that the same sentence held
as a **theorem** does not, and several results in this corpus turn on exactly
that difference (§5.4, obligation **O74**).

Clause (ii) is what makes the subject hard. Kleene's fixed-point theorem makes
clause (i) trivial to satisfy: adjoin to `α` the sentence

> `⊕` There is no proof, using `D`, of `0 = 1` from the union of `α` with
> **this sentence** (looking at itself).

`Willard2005` §1 records the warning: "Kleene, Rogers and Jeroslow [22, 24, 46]
each warned their readers that most axiom systems, similar to `α*`, were useless
on account of their inconsistency, **although they were technically
well-defined**." `Willard2016` Example 3.5 puts it more mildly — `α^d` "**may
be** inconsistent" — and adds the gloss: the encoding "is relatively easy, via
an application of the Fixed Point Theorem, but this sentence is ironically
**typically useless**!"

The corpus is the study of when it is not useless.

### 2.3 Threshold and anti-threshold

`Willard2009` Definition 1. Write `α ⊇ β` to mean that `α`'s set of formal
**axioms** includes all of `β`'s — "stronger than the more modest construct
that `α` proves all `β`'s theorems". Then for a consistent `α` and apparatus
`D`, the pair `(α, D)` is:

- a **Threshold** for the Second Incompleteness Effect iff *every* consistent
  `α* ⊇ α` fails to prove its own `D`-consistency;
- an **Anti-Threshold** otherwise — some consistent `α* ⊇ α` proves a theorem
  affirming its own `D`-consistency.

That `⊇` is axiom containment, not theorem containment, is load-bearing;
obligation **O63**.

### 2.4 Solovay's theorem and the two original branches

The constraint the whole corpus is built around was communicated to Willard by
**Robert Solovay in telephone conversations during April 1994**, generalising a
1985 theorem of Pudlák with methods of Nelson and Wilkie–Paris. Solovay never
published it. It is cited in at least six of Willard's papers; its most formal
presentation is `Willard2006a` pp. 4–5, as **Theorem 2**:

> Let `β` be any consistent axiom system canonically formalizing arithmetic
> (that is, with predicates `A(x,y,z)`, `M(x,y,z)` for `x+y=z`, `x·y=z`) such
> that **(A)** `β` proves successor totality `∀x ∃z A(x,1,z)`, and **(B)** `β`
> proves a `Π₁` theorem giving `A` and `M` the associative, commutative,
> distributive and identity properties. Then `β` **cannot** prove the
> non-existence of a Hilbert-style proof of `0=1` from its own axioms.

The corpus's only extended exposition of it is `Willard2001` Appendix A — and
that appendix proves a **weaker** version, "not quite as strong as the broader
version of Solovay's Theorem 2", with the virtue of a four-page proof
(`Willard2006a` item 7). Obligations **O5**, **O75**.

**The historical choices.** `Willard1993-TR` p. 2 reads the
theorem as forbidding two things *together*: a cut-permitting apparatus, and
Addition-totality. Willard explores two ways to relax one constraint at a time.
Theorem 2 above concerns Hilbert consistency. It does not classify every
deduction method that admits some form of cut.

| Branch | Retreat | 1993 derivation | 2016 restatement |
| --- | --- | --- | --- |
| **Tableaux line** | keep totality, **drop the cut** | Proposition 1 | Type-A under `d_F` |
| **Hilbert line** | keep the cut, **drop totality** | Proposition 7 | Type-NS under Hilbert |

`Willard2016` Example 3.3(b) restates the same split twenty-three years later
in the Type vocabulary — the two methods "whose natural hybridizations are
precluded by `++`" — without mentioning the 1993 derivation. Obligations
**O57**, **O71**; drift **D49**.

A third line, opened in 2009, belongs to neither: it changes only the
**axiomatization** (§7.4).

---

## 3. Language profiles

### 3.1 The Type classification

The first axis. Which of successor, addition and multiplication does the system
prove **total**? Following `Willard2016` Example 3.3, with `A(x,y,z)` and
`M(x,y,z)` as 3-way relations:

| Type | Proves total | Systems |
| --- | --- | --- |
| **Type-M** | successor, addition, multiplication | `Q`, `PA`, `PA+`. See §8 for exclusions by apparatus |
| **Type-A** | successor, addition | e.g. `IS(A)` with semantic tableaux |
| **Type-S** | successor only | Hilbert self-verification excluded under §2.4 |
| **Type-NS** | none | e.g. `ISREF(A)` with Hilbert deduction |

**What "multiplication" means in this table.** The *variable* operation `x·y`.
Multiplication by any **fixed** constant was total from the beginning:
`Willard1993-TR` printed p. 39 defines `Scalar_k(x)` as "a family of functions
that for *any fixed constant* `k` represents the scalar product of `k·x`", and
says outright that "**Unlike normal multiplication, scalar multiplication is a
function under `IS(A)`** because it is defined by `Scalar₀(x) = 0` and
`Scalar_{k+1}(x) = Scalar_k(x) + x`". `Willard2005`'s and `Willard2020`'s
**`Double`** is exactly that `Scalar₂`, and it sits inside the Type-A language.
So the boundary is about *uniform* multiplication, and is one more instance of
the fixed-parameter-versus-uniform split that runs through the whole programme
(obligation **O22**). Stated here because without it the whole boundary reads as
stronger than the corpus proves. Obligation **O17**.

**Other fixed parameters.** `Willard1993-TR` p. 12 describes internal
modus ponens for fixed proof codes x and y. Lemma 5.3 (p. 17) handles the
proof transformation T(p,k) with either argument fixed. Neither statement
supplies a uniform joint operation. On p. 37, each fixed numeral k admits a
substitution witness, while the system cannot prove the universally
quantified totality assertion. Observation A.10 (p. 46) likewise separates
a Δ₀ test of an alleged concatenation from provable totality of concatenation.
These are distinct uses of the difference between checking a result and
producing it uniformly. Obligations **O16**, **O22**.

**A fifth class sits off this lattice.** `Willard2011` defines **Type-Almost-M**:
`α` proves `∀x∀y∃z x+y=z` and `∀x∀y∃z x·y=z` **as theorems while treating none
of the totality sentences as axioms**, and writes them with genuine `+` and `·`
**function symbols** where the four classes above use 3-way predicates. So
Type-Almost-M is **not a point on the totality lattice at all** — it is the
axiom-versus-theorem distinction of §5.4 wearing a totality-shaped name, and
"many axiom systems that use function symbols '+' and '\*' fall technically
into" it.

**This codification adopts the four-class lattice** of `Willard2016` and
`Willard2020` as Axis 1, and places Type-Almost-M **beside** it rather than
within it, as a second and independent coordinate. Two consequences follow.
`Willard2011`'s `ξ^R` is a Type-Almost-M system — Appendix D: "`ξ^R` is thus a
Type Almost-M system that can prove multiplication is a total function (but
which does not contain Equation (5)'s totality statement as an axiom)" — and so
does **not** belong in the Type-A row (§8). And Willard's remark that
Type-Almost-M systems "verify their Herbrand but not also semantic tableaux
consistency" is the same phenomenon as `Ax-3`'s (§7.4), which is why that
section and this one describe one fact. Drift **D29**.

**Type-S describes a totality profile.** The exclusion concerns proving
one’s own Hilbert consistency under the remaining hypotheses of §2.4.
`Willard2016`, Example 3.3(a) (PDF pp. 6–7), also explicitly requires successor
to be injective and nonzero in its statement of `++`. Neither version rules
out the existence of Type-S theories. Neither settles their tableaux cell.

Willard weakens the *theory*, never the vocabulary: "total function" keeps its
usual meaning throughout, and a system that fails to prove `∀x∀y∃z M(x,y,z)`
is simply a system that fails to prove it. Obligation **O26**.

### 3.2 The grounding functions

When the arithmetic functions are given up as *functions*, something must
remain to build terms from. A function `F` is **Non-Growth** in the 2005 convention when
`F(a₁,…,a_j) ≤ Max(a₁,…,a_j)`; the corpus's base language is a set of such
functions, called the **Grounding** (or Ground-Level) functions.

The set varies, and the variation is not cosmetic:

| Source | Count | Members |
| --- | --- | --- |
| `Willard2002c`, `Willard2016` | **six** | subtraction, division, maximum, logarithm, root, count |
| `Willard2001`, `Willard2006a` | **seven** | the six plus predecessor |
| `Willard2005`, `Willard2020-LFCS` | **eight** (`U-Grounding`) | the six plus **addition** and `Double(x) = x+x` |

**Two lists of eight.** The earlier `G₀` in `Willard1993-TR` (printed
pp. 3–4) has Addition, Subtraction, Division, StringCount, Shift, Extract,
Andreverse and Address. Only the first three names recur in the 2005 list.
Even Division changes at zero. The report sets x/0 to 0, while
`Willard2005` p. 4 sets it to x. StringCount counts bit-pattern occurrences,
whereas Count counts ones among a specified number of low bits. See **D11**,
**D86**, obligations **O10**, **O97**.

The report writes addition totality as a Π₂ axiom. With Addition and
Double available as function symbols in 2005, the term x+y itself supplies
a bound on the sum. This lets the axioms fit the Π*₁/Σ*₁ restriction of
Definition 4 (§6.3). This consequence of the signature choice is distinct
from Willard’s stated convenience in naming numbers (pp. 4, 8, 19).
Obligation **O11**.

**Why Count and Logarithm?** In `Willard2001` Theorem C.2 (pp. 59–60),
making them primitive avoids the intermediate work of representing the
logarithm via an exponentiation encoding and constructing the bit count
NUON in the weaker language. This simplifies the representation of LinH
decisions by Δ⁻₀ formulas. Obligation **O34**.

Three variations are recorded rather than resolved. The **set size** itself
divides the corpus — six functions against seven, the seventh being
predecessor — and that divergence is drift **D23**, which also records that
neither count is load-bearing: `Willard2001` p. 10 permits Group-1 to be
expanded by "any larger set `F` of additional non-growth functions that is
axiomatized by any finite set of `Π⁻₁` axioms", with all theorems preserved,
so the only real constraint is non-growth plus finite `Π⁻₁` axiomatisability.
The **Non-Growth condition** itself differs (`Willard2006a` writes
`≤ Maximum(2, a₁,…,a_j)`; drift **D35**). And **`Root(x,y)`** rounds **up** in
`Willard1998`, `Willard2002c`, `Willard2004`, `Willard2005` and `Willard2006a`
but **down** in `Willard2001` and `Willard2016` (drifts **D53**, **D80**).
`Willard2006a` was missing from this split until 2026-09-05 (finding F-C2); its
`Root(x,y) = ⌈x^{1/y}⌉` is image-verified at `../extraction/willard2006a.md`
p. 6, as is `Willard2004`'s at that record's p. 4 — the latter appears in the
split without a drift id of its own, and its anchor is the extraction record. The corpus is split,
not one outlier against a consensus, and a codified grounding language must
choose.

The 2005 list adds the two growth functions to the **six** non-growth
functions on p. 4. Adding them to a seven-function list would give nine.

### 3.3 Formula classes

The bounded-formula hierarchy is relativised to whichever language is in play,
and the following table distinguishes the seven notation families indexed
by drift **D50** and two further families.

| Notation | Restriction | Papers |
| --- | --- | --- |
| `Δ₀`, `Π₁`, `Σ₁` | conventional | `Willard1993-TR`, `Willard2007-APAL` |
| `Δ*₀`, `Π*ₙ`, `Σ*ₙ` | **no multiplication symbol**; `M(x,y,z)` instead | `Willard2002a`, `Willard2004`, `Willard2005`, `Willard2011`, `Willard2020` |
| `Q*ₙ` | Boolean combinations, for Level(n+) | `Willard2004`, `Willard2005` p. 5 |
| `Δ^R₀`, `Π^R₁`, `Σ^R_k` | quantifier-bounding terms use **only `Max`** | `Willard2009`, `Willard2006-WoLLIC` |
| `Δ⁻₀`, `Π⁻ₙ`, `Σ⁻ₙ` | over the grounding primitives | `Willard2001`, `Willard2002c`, `Willard2006a` |
| `Δ₀⁺`, `Π₁⁺` | non-growth language including machine simulation | `Willard1998` pp. 302–303 |
| `Δ^ANC₀`, `Π^ANC_n` | over the Additive-Naming language | `Willard2016` §5 |
| `Δ^Q₀`, `Π^Q_n` | over `L^Q`, every `C_J` replaced by `E_{J−1}` | `Willard2016` §5 |
| `Δ₀^⊕`, `Π₁^⊕`, `Σ₁^⊕` | bounded integer and bounded real quantifiers | `Willard2005-TAB` p. 13, `Willard2006b` pp. 8–9 |

`Willard2009` compares the starred and R classes (p. 20) and the R and
minus classes (footnote 3, p. 13). A further explicit relation occurs in
`Willard2006b` p. 9. There `Π⁻₁` consists of the `Π*₁` sentences without
Addition or Double. Keep this restriction local to that paper.

**Definition versus theorem scope.** The Max-only row gives the chosen
syntax. In `Willard2009` Remark 2 (p. 15) Willard says Theorem 4 would
still hold with Addition allowed alongside Maximum in the bounding terms.
This is a remark about that result, not permission to widen all R-class
results. Obligation **O68**.

Two further cautions. `Willard1993-TR` writes `Δ₀/Π₁/Σ₁` for what 2005 writes
starred — the analogous levels are over different signatures (§3.2). And it is the **growth
class**, not the signature, that is load-bearing: `Willard1993-TR` Remark 6 (p. 34)
says so directly (obligation **O13**).

---

## 4. Deductive apparatuses

### 4.1 The catalogue

`Willard2016` Example 3.1 and `Willard2020` Example 3.1 name four textbook
apparatuses and one of Willard's own:

| Symbol | Source | Rules | Logical axioms |
| --- | --- | --- | --- |
| `d_E` | Enderton §2.4 | modus ponens only | a 4-part schema |
| `d_M` | Mendelson §2.3 | modus ponens + generalization | compressed |
| `d_H` | Hájek–Pudlák §0.10 | modus ponens + generalization | compressed |
| `d_F` | Fitting, Smullyan | tableau elimination rules | **none** |
| `d_ER` | `Willard2016` Def. 5.6 | modus ponens only | **six** schemas |

`d_ER` is `d_E` with tautologies proved rather than assumed — "because the
problem of identifying tautologies is NP-hard" — using Mendelson's three
propositional schemas plus Enderton's three quantifier schemas.

**Definition** (`Willard2016` Def. 3.2). A **Hilbert-style** apparatus is any
`D` that employs a modus ponens rule and satisfies Gödel's Completeness
Theorem. The definition is by property, not by presentation.

### 4.2 The apparatus-identity thesis

`Willard2020` Example 3.1 states it in Willard's own voice:

> **AN IMPORTANT POINT** is that while proofs have different lengths under
> different apparatuses, **all the common apparatuses produce the same set of
> final theorems** from an initial common axiom basis of `α`

— justified in footnote 2 "because all the common apparatuses satisfy the
requirements of Gödel's Completeness Theorem".

So the apparatus axis is **not** a strength axis. It is a **proof-length**
axis. That is precisely why it can carry an incompleteness boundary:
`Willard2002a` Theorem 2.2 (p. 7) notes that cut elimination guarantees the combined
proof **exists** while its length "can certainly be **super-exponentially
longer**". The apparatus axis is extensionally degenerate and intensionally
decisive, and the codified statement must say both. Obligations **O38**,
**O40**.

### 4.3 "Cut" means two unrelated things

The corpus's most dangerous collision, and Willard disambiguates it twice, in
two different forms. `Willard2009` p. 16:

> "In the proof-theory literature, the definition of a **'Definable Cut'** is
> **formally unrelated** to Gentzen's notion of a sequent calculus deductive
> **'cut rule'**, despite their very similar sounding names."

and more briefly at `Willard2004` p. 348, after defining a Definable Cut by
Eq. (4):

> "Definable Cuts have been studied by a very extensive literature […].
> **They are unrelated to Gentzen's notion of a Sequent Calculus 'Deductive Cut
> Rule'.**"

- The **cut rule** is Gentzen's. Its absence defines the cut-free apparatuses;
  its recovery is what §4.5 is about.
- A **Definable Cut** is a formula `φ` with `α ⊢ φ(0)`, `α ⊢ ∀x(φ(x) ⇒
  φ(x+1))`, `α ⊢ ∀x∀y<x(φ(x) ⇒ φ(y))` — the Nelson–Pudlák–Wilkie–Paris device.
  `Willard2009` adds the fact that makes them ubiquitous: "**all** axioms
  systems, strictly weaker than Peano Arithmetic, contain some definable cut
  that is not provably equivalent to the full set of integers."

The three clauses just given are `Willard2006a` Eq. (4)'s form, and they are
**one of four inequivalent definitions** the corpus uses: `Willard2001` p. 5
replaces `φ(0)` with a schema over all fixed numerals, `Willard2002a` Eq. (1)
omits downward closure, and `Willard2020-LFCS` Definition 4 replaces
successor-closure with a conditional on the graph of `ω_j` (§7.3). That is drift
**D32**, and it is the drift entry a reader enumerating divergence for "cut"
wants.

**The name collision itself carries no drift id, and should not.** A drift
entry records a divergence *between papers*; here the papers agree. Willard
disambiguates the two senses twice, in the same direction both times, and no
paper uses either word in the other's sense. What makes the collision
dangerous is the reader's inheritance from the wider proof-theory literature,
not any inconsistency in the corpus — so it is recorded as a standing hazard
here and as obligations **O52** and **O78**, not as drift.

Willard's own systems are **not** cut-localized (`Willard2002c` Remark 6, p. 6): their
consistency statements are global, not relativised to a definable cut.

**Which proof device?** In `Willard2006a` p. 12 the choice depends on the
deduction method. Definable cuts and thinnings serve the Hilbert arguments.
When definable cuts are ill-suited to a cut-free argument, the generalized
Gödel sentence denies that a pair (y,z) certifies its own proof. In
`ShortPrf^λ_α(x,y,z)`, y codes a proof of x from α and `y = Log^λ(z)`.
The extra coordinate constrains which proof codes qualify. The 2004
argument combines devices from both lines (**D40**, **O52**).

**Cut in the metatheory.** Remark 2 of `Willard1993-TR` (printed p. 24)
explains the proof of Lemma 7.1. From proofs of α and α ⇒ β, cut
elimination establishes the existence of a cut-free proof of β. Willard
can omit its construction. No bound on the size of the eliminated proof
follows from that convention. Read such arguments as existence arguments
unless an explicit construction is supplied. Obligation **O19**.

**Tangibility and cuts.** In `Willard2001` Definition 1.2, Eq. (2)
(pp. 4–6), provability of Ψ and tangibility of x imply Ψ restricted
to x on its unbounded universal quantifiers. The proof code y is unrestricted.
The following are the alternatives in the introductory results (i) and (ii).
For the indexed predicates k is fixed, k ≥ 2.

| Proof method | Predicate on x | Arithmetic permitted in the example |
| --- | --- | --- |
| Hilbert or Gentzen with cut | TangPred, ∃v x < v−1 | neither addition nor multiplication total |
| Same methods | TangDiv₂, ∃v x < v/2 | Bitwise-Or total |
| Cut-free, including tableaux or Herbrand | TangRootₖ, ∃v x < v^(1/k) | addition total |

A definable cut requires provability at each fixed numeral, downward closure
and successor closure. The first two are the tangibility criteria. Successor
closure can hold, but is not required. On p. 6 item III, `ISREF(A)` cannot
establish that TangPred is a cut, whereas `IS^λ(A)` can do so for its
TangRoot. The introductory list does not itself prove all those apparatus
variants. See Remark 3.8 (p. 15) for the citation behind `ISTR` and Remark
5.6 (p. 34) for the stated cut-free extension. Obligations **O28**, **O29**.

**Earlier uses and later terminology.** The report already speaks of
tangible Δ₀ sentences (printed p. 30) and tangible power (p. 34). These are
informal uses. The named predicates occur in `Willard1998` p. 300. The
2011 treatment instead organizes the argument around stability. The C6
inventory did not find the earlier term there. A change in vocabulary
alone cannot establish abandonment of the idea. Obligations **O15**, **O58**.

**The DIMACS variants.** `Willard1998` pp. 300–306 uses ∃z x = z−1 for
TangPred and ceiling for Root, versus ∃v x < v−1 and floor in
`Willard2001` pp. 4, 9 (**D79**, **D80**). Its `ISREF` uses size reflection.
Page 306 already couples Bitwise-Or to TangDiv₂ and addition to a cut-free
method with TangRoot. The `ISTR` proof cited in 2001 Remark 3.8 remains
unwitnessed (G2, G17).

In the same chapter, pp. 308–309, `ISREF^R` bounds the output computation by
R. The Cognitive Conjecture asks for consistency at PAX for some R growing
faster than polylogarithmic bounds. Theorem 9.5 (p. 314) conditionally
rules out a PA proof of the specified SAT time bound. Theorem 9.6
(`sketch`) uses the stronger premise of consistency preservation for the
mapping to infer P ≠ NP. Neither establishes that premise. Page 315’s
`ISTM^λ` changes the numeral axioms and bounds the time at which a tape
could contain a contradiction proof. Cascade self-verification requires
a separate exclusion of concatenated proof codes for each fixed number
of pieces. The chapter refers the either-or claims elsewhere. These
conditional proposals are part of the 1998 programme (**O96**).

### 4.4 The tableau apparatus, and which definition to fix

Semantic tableaux is presented three ways across the corpus (drift **D54**):
**eight** primitive rules with bounded quantifiers as distinct syntactic objects
(`Willard2007-APAL` Def. 1, `Willard2005` §2), or **six** with bounded
quantifiers as abbreviations (`Willard2020` Appendix, `Willard2020-LFCS` App. A,
`Willard2002c` §2). `Willard2002a` gives six with a *simultaneous*
multi-variable `∀`-elimination.

This document fixes **`Willard2007-APAL` Definition 1's eight rules** as
canonical, because `Willard2009` Appendix B invokes them **by number** — its
Lemma 5 uses rules 6, 7 and 8 — and a reader holding a six-rule list cannot
follow it. Two conventions travel with the choice and must be stated rather
than inherited: whether the root is `¬Φ` **rewritten in prenex\* form**
(`Willard2002c`, `Willard2005`: yes), and whether `∀`-elimination terms may
mention only **previously introduced** parameters (`Willard2002c`,
`Willard2005`: yes). Obligation **O42**.

### 4.5 Three devices that recover the cut

All three solve the problem §4.2 names — cut elimination preserves theoremhood
but destroys length — and no paper presents them together.

| Device | Source | Mechanism |
| --- | --- | --- |
| **LEM as axioms** (`Xtab`) | `Willard2020` p. 11 (definition; the Appendix carries the proof-tree formalism it refines — drift **D42**) | admit `℧ ∨ ¬℧` for **arbitrary** `℧`; branch; hang the two subproofs |
| **LEM at `Δ₀` only** | `Willard2007-APAL` Lem. 1(i) (p. 13) | the same construction, but `Φ ∨ ¬Φ` is required only for every **`Δ₀`** sentence `Φ` — a weaker hypothesis, and a point on the `Z` dial (§8.1) |
| **Restricted-cut hierarchies** | `Willard2005` §2; `Willard2004` §6; `Willard2009` Def. 7 | `Tab-ℜ-List`, `Tab₁List`, `Tab-1`, `Herb−k`, `R(i,j)`: a sequence of proofs whose **intermediate theorems** are confined to a class |
| **Passive Induction** | `Willard2007-APAL` §3 | instantiate the induction axiom at a formula with **no free variables**; four branches result, two of which close immediately |

Each yields the **Linear-Sum Effect**: from proofs of `Ψ` (length `L`) and
`Ψ ⇒ Γ` (length `G`), a proof of `Γ` of length `O(L + G)`. The effect carries
three names of its own — *Tableaux `Δ₀` Compression* (`Willard2007-APAL`
Def. 5), *Hyper-Constructivity* (`Willard2002a` Def. 6.1), and the unnamed `∗`
invariant of `Willard2007-APAL` Appendix B. Drift **D30**; obligations
**O43**, **O55**.

Passive Induction deserves emphasis: it obtains the effect from the **induction
schema the system already has**, with no added axiom, and it is what
`Willard2009`'s Appendix B depends on.

### 4.6 Apparatus generality and its proof status

`Willard2001` Remark 5.6 (p. 34) extends the λ scheme in words to Herbrand, resolution and cut-free sequent calculus.
`Willard2002a` p. 5 (2002) — Herbrand, **resolution**, cut-free sequent
calculus, subject to replacing `V` by an apparatus-specific `V_d`.
`Willard2005` Remark 1 (p. 20) — cut-free sequent, Herbrand, `Tab-Q*₁-List`, and a
`Q*₁`-restricted **Hilbert** variant. `Willard2004` §7. `Willard2006a` p. 30.
`Willard2020` §8 — `Res`/`Xres`.

These generalizations are `stated-only`. They include both affirmative
and negative claims. In particular, the 2005 Hilbert variant restricts
intermediate formulas, so it cannot be substituted for ordinary Hilbert
deduction in §8. Obligations **O4**, **O67**, **O80**.

---

## 5. The construction

The four groups below follow `Willard2005` pp. 8–10. The earlier
`Willard1993-TR` (printed pp. 3–4) places constants and arithmetic together
in Group-1, then gives reflection and self-reference in Groups 2 and 3.
See the [systems registry](registry/systems.md) for the individual presentations.

### 5.1 The four axiom groups

**Group-0 — constants and naming.** In 2005 four axioms specify constants
for 0 and 1, Addition and Double. Terms name n ≥ 2 using O(log n)
function occurrences. In contrast, `Willard2001` p. 10 gives `IS(A)` a
constant for each natural number, even though it too uses tableaux.
A naming scheme depends on the language as well as the proof method.

**Group-1 — the finite base.** The 2005 finite Π*₁ set F together with
Group-0 must prove all true Δ*₀ sentences. In 2001 Group-1 includes the
explicit totality axiom (6) and a finite Π⁻₁ part for the relations and
grounding functions. Do not move the 2001 existential axiom unchanged
into the 2005 norming argument.

**Group-2 — the reflection schema.** For each `Π₁`-class sentence `Φ` of the
base theory's language, the axiom

> `∀y { Prf_A(⌜Φ⌝, y) ⇒ Φ }`

The index set is **the `Π₁`-class sentences, not the `Π₁`-class theorems of
`A`** (`Willard2005` Eq. 5). The distinction is worth stating because the two
readings are easy to run together and only one of them is decidable: for a `Φ`
that `A` does not prove, the axiom is vacuously true rather than absent, so the
schema is well defined without deciding theoremhood. This group is **infinite**
by construction — there are infinitely many such `Φ` — and it is what Axis 4
(§5.6) attacks.

**Group-3 — the self-referential axiom.** A single sentence asserting, of the
union of Groups 0–2 **with itself**, that `D` derives no contradiction from
them. **What counts as a contradiction is a free parameter** — the consistency
*level* of §5.2 — and it must be fixed before a system is identified:
`Willard1993-TR` and `Willard2001` take it to be a `D`-proof of `0=1`
(Level(0−)), while `Willard2005`'s `IS_D(A)` takes it to be `D`-proofs of both
a `Π*₁` sentence and its negation (Level(1), Eq. 6). Built by the Kleene fixed
point over a substitution predicate.

The essential technical requirement is that Group-3 admit a **`Π₁`-class**
encoding. `Willard2005` stresses that a `Π*₁` — not `Π*₂` — encoding is what
makes the preservation argument work.

**A second proof predicate.** `Willard1993` p. 327 offers `Prf*_A` and
`Willard1993-TR` Lemma 5.4 (p. 19, informal sketch) gives `Prf2_B(x,y₁,y₂)`.
Here y₁ is a proof and y₂ records successive states of the machine checking
it. For the weaker IS2 construction, the report says the results of its
sections 6–14 translate by replacing the proof code with this pair, without
requiring the full Appendix A construction. The trace is already present
in Willard’s presentation. Obligation **O20**.

### 5.2 What Group-3 asserts: the consistency level

Group-3 can say more or less, and how much it says is an independent axis.

| Level | The axiom asserts | Introduced | Systems at this level |
| --- | --- | --- | --- |
| **primitive / Level(0−)** | there is no `D`-proof of `0=1` from me | `Willard1993-TR`; `Willard2001` Thm 3.4 (p. 13, `full`), Thm 4.3 (p. 20, `full`) | tableaux `IS(A)` (2001 Eq. 8), Hilbert `ISREF(A)` (reflection implies consistency), `ISCE(A)` (`Willard2006a` Thm 3, p. 6 — "the non-existence of a **Hilbert-style** proof of `0=1` from itself"), `IQFS(β)` (`Willard2016` Thm 6.7, p. 24, whose minimal-proof argument is over proofs of `0=1`), and `Willard2009`'s `Ax-3*` (Thm 4, p. 14, `full`), whose added axiom denies a Herbrand proof of `⊥` |
| **Level(0)** | no `Δ₀`-class sentence and its negation both have proofs | `Willard2011` Def. 5.6 (p. 17) | `ξ^R`, at the `Δ^R₀`-relativised **Level(0^R)** (App. D, pp. 48–50; stability `stated-only`, §6.10). Footnote 33 (p. 49) calls this "stronger than [68]'s main theorem", that is, than `Ax-3*` in the row above |
| **Level(1)** | for no `Π*₁` sentence `Ψ` do proofs of both `Ψ` and `¬Ψ` exist | `Willard2002c` Thm 2 (p. 11, `full`) | `IS-1(A)`, provided `A` together with the Group-1 schema is consistent; `Willard2005`'s `IS_D(A)` (Eq. 6); `Willard2011`'s `ξ*`, `ξ**` and the Hilbert configuration `ξ⁻`, provided each is EA-stable (Thm 5.9, p. 18, `full`; stability proved only for `ξ*`, §6.10) |
| **Level(n)** | as Level(1), over `Π*ₙ` | `Willard2004` §1 (p. 3) | none constructed — the dial's negative half (§7.5) |
| **Level(n+)** | as Level(n), over `Q*ₙ` | `Willard2004` §1 (p. 3) | none constructed — Thm 1 (p. 6, `full`) closes Level(2+) |

**The subscript matters.** In `Willard2001` pp. 10–11, `IS(A)` adds
addition totality by (6) and excludes a semantic tableaux proof of `0=1`
by (8). Its variant `IS^λ(A)` instead uses the reflection scheme (9).
In `Willard2005`, `IS_D(A)` names the apparatus and excludes a pair of
opposing proofs at Level(1). The four groups do not make these three
Group-3 assertions interchangeable. Obligation **O7**.

`Willard2004` §§1–2 state the crucial qualification:

> All definitions of consistency, from Level(0−) up to Level(n+) **for any n**,
> are equivalent to each other under strong enough models of Arithmetic.
> However, many weak axiom systems do not have a mathematical strength to
> formally prove and recognize this equivalence.

So the hierarchy is non-trivial **only** for the weak systems this corpus
studies — which is the point, not a defect. `Willard2002c` gives the concrete
reason Level(1) is a genuine advance on Level(0−): "there exists **no decision
procedure** for enumerating all true `Π⁻₁` sentences." Obligations **O41**,
**O45**, **O59**.

**Choosing the level.** `Willard2002c` p. 2 gives a useful rule for
comparing results. A negative theorem excludes more possibilities if
it rules out even the weakest candidate for consistency. A positive
construction establishes more if it attains the strongest feasible
level. The ordering applies with the other parameters held fixed. **O59**.

### 5.3 Why the growth restriction is what makes it work

The corpus's single unifying device. Two sequences from the same start
(`Willard2020-LFCS` p. 11, Eqs. 7–8):

> `x₀ = y₀ = 2`,  `x_i = x_{i−1} + x_{i−1}`,  `y_i = y_{i−1} · y_{i−1}`

so `x_n = 2^{n+1}` and `y_n = 2^{2^n}`, hence

> `Log(x_n) = n + 1`  but  `Log(y_n) = 2^n`.

A system that can name `y_n` can name, in `O(n)` symbols, an integer whose
binary encoding is `2^n` bits long — long enough to swallow the system's own
proof of its own consistency, and short enough to be written down. A system
restricted to `x_n` cannot. **That asymmetry is the mechanism of the entire
corpus**, and it recurs in nine places under nine guises (see
[`concordance/replication-map.md`](concordance/replication-map.md) §1).

`Willard2006a` pp. 7–8 gives the three-way ordering that organises the Hilbert
line: the **incremental** convention `C_i = C_{i−1}+1` "grows too slowly" to be
Continuously Expanding; the **multiplicative** `C_i = C_{i−1}·C_{i−1}` is too
fast to be self-justifying; the **additive** `C_i = C_{i−1}+C_{i−1}` is
"simultaneously *sufficiently slow* to satisfy Theorem 3's self-justification
property while also *sufficiently fast* to satisfy the continuous expansion
property."

And the same device is what the **negative** proofs consume.
`Willard2000-TAB` §5:

> Many readers will smile with amusement when they learn **the true reason**
> that the Semantic Tableaux version of the Second Incompleteness Theorem
> breaks down when Multiplication is changed from a total function into a
> 3-way relation. It is essentially that **Lemma 8 and its short proof then
> become no longer valid**. … **Without it, our proof of the Semantic Tableaux
> version of the Second Incompleteness Theorem collapses entirely!**

`Willard2002a` §7 and `Willard2004` p. 4 say the same of their own proofs. So
the affirmative and negative halves of the corpus are two readings of one
observation. Obligations **O44**, **O50**, **O76**.

### 5.4 Axiom versus theorem

Under a cut-free apparatus, holding a sentence as an **axiom** is not the same
as proving it. Three results turn on this.

`Willard2005` §6 exhibits `NS^{k,m}_D(A)`, identical to `IS_D(A)` except that
the `Σ*₁` sentence `Υ(k,m)` is added to Group-0. **Both systems prove
`Υ(k,m)`.** But in `NS` it is an axiom, which shortens proofs by a constant
`C > 2^m_k` and thereby changes what the word "this" in the Group-3 axiom
refers to. `IS_D(A)` is consistent whenever `A`'s `Π*₁` theorems are true
(Theorem 5). `NS^{k,m}_D(PA+)` is **inconsistent** for every `k` above a
threshold when `D` is `Tab-U*₁-List` (Theorem 6, §7.3). Willard asserts the
same "for most inputs `(k, m, D, A)`" (p. 32), and the rest of that claim is
Remark 8, `stated-only`.

`Willard2007-APAL` p. 30 states the distinction most sharply, of
`Willard2009`'s system:

> **One of these systems** is even able to prove the theorem that
> multiplication is a total function,
> in a context where [45]'s main result would **collapse entirely** if such a
> statement about multiplication's totality property was merely changed from
> being a **theorem** into becoming an **axiom**.

And `Willard2016` Remark 7.4 (p. 27) uses the same lever in the benign direction:
`IQFS^R` adds sentences already provable from Groups 0–1 **as axioms**, purely
to shorten proofs, with no effect on consistency.

Drift **D29**; obligations **O18**, **O74**.

### 5.5 The Hilbert line: the naming convention is the system

On the Hilbert line the four groups barely change between papers. What changes
is Group-0's naming convention — that is, the growth rate of §5.3.

| Convention | `C_i` | System | Source | Verdict |
| --- | --- | --- | --- | --- |
| incremental | `C_{i−1} + 1` | `ISREF(A)` | `Willard2001` Thm 3.4 (p. 13, `full`) | **works**, not Continuously Expanding |
| **additive** | `C_{i−1} + C_{i−1}` | `ISCE(A)`; `Willard2011`'s `ξ⁻` | `Willard2006a` Thm 3 (p. 6, `full`); for `ξ⁻`, App. D-3 (p. 46, stability `stated-only`) | **works**, Continuously Expanding |
| Hybrid(H) | `⌈2^{[Log i]^H}⌉·C_{i−1}` | — | `Willard2006a` p. 30 (`stated-only`) | `H=1` works, `H>1` fails |
| multiplicative | `C_{i−1}·C_{i−1}` | — | `Willard2006a` Thm 4 (p. 7, `full`) | **fails**, under the three hypotheses stated below |
| θ Up-Walking | three constants only | `IQFS` | `Willard2016` Thm 6.7 (p. 24, `full`, **conditional** on Conj. 6.6, p. 24, `stated-only`) | works, *conditionally* |

`ISCE` **is** `ISREF` with the convention upgraded. `Willard2006a` p. 8 says
so: "A degenerate version of Theorem 3 — with the incremental naming convention
replacing the additive method — was established by the Theorem 3.4 of [46]",
where [46] is `Willard2001`. Obligation **O47**.

**What the multiplicative exclusion assumes.** Theorem 4 does not say that the
naming convention alone causes failure. It says that no consistent `α` proves
its own Hilbert consistency when `α`

1. contains all the multiplicative convention's axioms,
2. proves every `Π⁻₁` theorem of Peano Arithmetic, and
3. has the **Concise Encoding** property (Definition 1, p. 23), which p. 7
   calls "slightly stronger than a requirement that a `Δ⁻₀` predicate identify
   all `α`'s axioms".

Theorem 4\* (Remark 1, p. 7; proof p. 40, `sketch`) keeps the first hypothesis
and replaces the other two by a single `Π⁻₁` theorem `W` of PA. No consistent
r.e. `α ⊃ W` using this convention can verify its own Hilbert consistency.

**`ξ⁻` is this line in the 2011 vocabulary.** It names constants by
`Add(K_i, K_i, K_{i+1})` (Eq. 49, p. 46). That is the additive convention, so
`ξ⁻` belongs with `ISCE` and not with `ISREF`. Willard says of the resulting
self-justifying system: "Except for minor changes in notation, this result
represents a new way of proving [66]'s Theorem 3" (p. 46), where [66] is
`Willard2006a`. Page 47 adds, without proof there, that the multiplicative
schema (Eq. 50) leaves a configuration that "*is not even 0-stable*". The
consistency level claimed for `ξ⁻` is higher than `ISCE`'s. See §6.10 and
**D87**.

`IQFS` is the line's endpoint and its most radical member. Its Group-0 replaces
the naming schema entirely with four **Up-Walking axioms** governing an
indeterminate primitive `θ` that walks the powers of 2 — so the system needs
only the constants 0, 1, 2 to reach every integer, where `ISCE` needed
infinitely many. `θ` is admitted precisely because it is **under**determined: a
**Q-Function**, one for which the axioms permit uncountably many distinct
solution sequences (`Willard2016` Def. 3.6). Its term for `n` costs
`O(Log³ n)` symbols as a tree, `O(Log n)` as a DAG.

### 5.6 Finiteness of the axiomatization

Group-2 is infinite by construction. Three results reduce it, and each charges
a price the codified statement must state.

**`Willard2011` has two stages.** A single global simulation sentence
`GlobSim` lets the base derive `∀x Test^ξ_j(⌜Ψ⌝,x)` for each `Π^ξ₁` theorem
Ψ being simulated (Remark 6.9, Eq. 32, p. 24). Standard-model equivalence
alone gives the weak base no derivation of Ψ from that sentence.

Appendix G adds **three sentences** to the base. They are Φ, the global
simulation sentence and the self-consistency sentence for the construction.
A theorem is *Braced* when the base with Φ proves the implication from
its Test form to Ψ. Theorem G.2 (p. 55, `full`) gives these theorems
in their original form. Theorem G.3 (p. 57, `sketch`) allows any fixed
`c > 0`, counting both bounded and unbounded quantifiers, and covers all
`Π^ξ₁` theorems with at most c quantifiers. The level is 1 for `ξ*`, `ξ**` and
`ξ⁻`, and 0 for `ξ^R`. The distinction matters for [question 2 in the
correspondence](../prose/to-dw-20201206z.txt). Choosing a system for each
bound leaves open whether one finite replacement recovers the entire
unbounded family in its original form. **O23**.

**`Willard2014` §§5–6** — `IS_D^#(β)`, a finite-Group-2 variant. For
standard-model-valid `A` and a kernel index `i`, a finite `β_{A,i}` exists such
that `IS_D^#(β_{A,i})` proves the `i`-th **kernel image** of every `Π*₁`
theorem of `A` (Thm 3, p. 7, `sketch`). *The price:* the finite system proves not the theorems
of `A` but their kernel images `∀x Test_i(⌜Ψ⌝,x)`, and Example 2 notes that PA
equates the two while a weak system may not. `Willard2014` is a corpus item
ruled `motivation`, and this is the only place it is used here.

**`Willard2016` Remark 7.3** (p. 27) — the same reduction "will routinely
generalize" to `ISCE`, `IQFS` and `IQFS*`. *Status:* `cited`, not proved.

---

## 6. The preservation engine

Every affirmative result in the corpus has the same shape: *given a base theory
`A` satisfying some condition, the constructed system `IS_D(A)` is consistent.*
This section states the machinery that proves it. `Willard2005` §5 is the
fullest treatment and is followed here; the other papers' versions are given as
the variants they are.

### 6.1 What has to be proved and which bases qualify

The construction of §5 makes clause (i) of self-justification trivial. Clause
(ii) — that the result is *in fact consistent* — is the whole difficulty, and
it is what "consistency preserving" names.

`Willard2005` Definition 1 fixes the target: a map `ℑ(•)` from an axiom basis
to a system is **consistency preserving** iff `ℑ(A)` is consistent whenever
`A`'s `Π*₁` theorems are valid in the standard model.

Six conditions on inputs and bases appear
below. Read the first row as the convention for §§6.2–6.8. The last row
constrains a component of a generic configuration.

| Hypothesis on the base theory | Source |
| --- | --- |
| `A`'s **`Π*₁` theorems** are valid in the standard model | `Willard2005` Def. 1 |
| **`β` together with Groups 0 and 1** is consistent | `Willard2016` Def. 5.2 |
| **`A` together with the Group-1 schema** is consistent | `Willard2002c` Thm 2, p. 11 |
| **all `β`'s axioms** hold in the standard model | `Willard2020` Def. 4.3 |
| **regular consistency** requires a Δ⁻₀ proof predicate and valid Group-2 instances for every Π⁻₁ sentence | `Willard2001` p. 12 |
| the fixed base B^ξ has true axioms and proves every true Σ^ξ₁ sentence | `Willard2011` Def. 3.4, p. 9 |

**Comparison under fixed conventions (editorial).** For the same input
language, standard interpretation and sound deduction, truth of all axioms
implies truth of the `Π*₁` theorems. Thus a *fixed* map preserving consistency
on the 2005 domain also does so on the 2020 domain. This implication does
not identify two different maps. If Groups 0–1 are true in that same model,
it also witnesses consistency of their union with a true base. Without a
shared interpretation and an alignment of the groups, the definitions alone
give no unconditional ordering of all three domains. See **D55**.

### 6.2 The envelope: bounding how far a sentence really reaches

The difficulty is that a cut-free proof of `0 = 1` could in principle be
enormous, and the system's own axioms — including the self-referential one —
must be shown consistent against *all* of them. The device that makes this
tractable runs through the entire corpus: attach to each sentence a **bound on
how far its unbounded quantifiers actually reach**, then show the bound
survives every deduction rule.

`Willard2001` Definition 1.1 is the common ancestor: `Φ^i_j` is `Φ` with its
unbounded universals rebounded by `i` and its unbounded existentials by `j`.
The construct is then rebuilt five times:

| Source | Form | Note |
| --- | --- | --- |
| `Willard2001` Def. 1.1 | `Φ^i_j`; `Φ^i = Φ^i_∞` | the ancestor |
| `Willard2002c` §1.2 | the `(L,M)`-**Conservative Branch**: `Val(u) ≤ Min(M, L·2^d)` for a new parameter at depth `d` | with **PROBE** and the `½` |
| `Willard2004` §6 | **`G-good`**, measured by `ℑ(H) = Σ χ(p_i)` | the direct ancestor of `Normed` |
| `Willard2005` §5 | **`App∀(a)`** / **`App∃(b)`** (Eqs. 16–17) | bounded quantifiers explicitly **unaffected** |
| `Willard2011` §4 | **`Scope_E(Υ,N)`** with `E(N) = 2^N`; **`Good(N)`**; **`♯(Υ)`** = the largest such `N` | one measure replacing the `(a,b)` pair |

`Willard2011` Definition 4.5 gives the balance its simplest statement in the
corpus — a configuration is **Tight** when every inconsistent `β` above the
base satisfies `Log(q_β) ≥ ♯(β) + 2`. That is the growth restriction of §5.3,
written as an inequality between a proof's length and its envelope.

The construct that carries the envelope through a proof is likewise renamed at
every appearance — the conservative branch (`Willard2002c`), the **Partial
Proof** with its **Open Branch** and **Bottom Node** (`Willard2004` §5), the
**Semantic Tableaux Fragment** with its **Major Branch** (`Willard2007-APAL`
Def. 16), the **pivotal branch** (`Willard2009` Lem. 5). One construct, four
names; drift **D56**.

### 6.3 `Normed(a,b)` and `θ`-Compactification

`Willard2005` Definition 4. For `a > b ≥ 1`, a system `α` is **`Normed(a,b)`**
iff

1. every axiom of `α` is a `Π*₁` sentence satisfying `App∀(a)` or a `Σ*₁`
   sentence satisfying `App∃(b)`; and
2. **`α`'s language employs the eight U-Grounding function symbols and
   absolutely no other function symbols** — a clause Willard says is "designed
   to preclude `α` from employing a multiplication function symbol — **or any
   of its many functional equivalents**".

Clause 2 is where the language profile of §3 enters the engine. It is not a
convenience; §6.7 shows the engine is *impossible* without it.

`Willard2005` Definition 5. For `α` `Normed(a,b)`, `Φ` a `Π*₁` or `Σ*₁`
sentence, `p` the Gödel number of a `D`-proof of `Φ` from `α`, a positive
constant `θ < 1/3`, and the side condition `p ≤ ⌈a/b⌉ + 1` (Eq. 18) — the
apparatus `D` is **`θ`-Compactified** iff every such tuple satisfies

- **(A)** if `Φ` is `Σ*₁`, then `Φ` has `App∃(b·p^θ)` validity;
- **(B)** if `Φ` is `Π*₁`, then `Φ` has `App∀(a/p^θ)` validity.

In words: a proof with Gödel number `p` can stretch the envelope by at most a factor
`p^θ`. Willard calls this "the main engine used to prove `IS_D(·)`'s
consistency preservation property… **It did not exist in our prior papers**".

### 6.4 Theorem 1 — the engine

> **`Willard2005` Theorem 1** (p. 19, `full`). If `D` is `θ`-Compactified for
> some positive `θ < 1/3`, then the `IS_D(·)` mapping is consistency
> preserving.

The conclusion is conditional on the input theory’s `Π*₁` theorems being
true in the standard model. The hypothesis quantifies over proof **codes**
for a particular deduction method and numbering. It must be checked afresh
when those change. §6.10 gives Willard's 2011 form of this engine, stated for
an arbitrary configuration.

**Checking the last inequality (editorial, O1).** On p. 20 choose the
opposing pair minimizing the maximum m of its two proof codes. Norming at
`(m−1,1)` gives the code bound `p ≤ m` in (18). The proof compares
`g = (m−1)/m^θ` with `h = m^θ`. For θ = 1/4, m ≥ 3 suffices for
`m−1 > m^(2θ)`. For the full interval 0 < θ < 1/3, **m ≥ 4** suffices,
since `m−1 ≥ 3m/4 > m^(2/3)`. At m = 3 and θ = 8/25 the strict
inequality fails (`3^16 > 2^25`). Nevertheless, at m = 3 both bounds lie
between 1 and 2 for every allowed θ. By (16)–(17) on p. 18 they admit
exactly the same natural numbers, still giving the contradiction.
For m ≤ 2 even Definition 4’s `a > b` fails here. Applying the argument
requires excluding such a pair in the chosen numbering. Appendix A (pp. 39–40) opens a tableau with a parenthesis coded
between 32 and 55 in base 64, and a nonempty list concatenates such
trees. This excludes the small codes for those concrete encodings.
It is not a bound on an arbitrary numbering of D.

### 6.5 Discharging the hypothesis for semantic tableaux

`Willard2005` §5.2 and Appendix B. Some machinery first.

A **`Z`-Based Deduction Tree** differs from a tableaux proof tree in two ways
(p. 22): its root stores an **axiom of `Z`** rather than the negation of a
target theorem, and its branches are **not required to close**. For such a
tree: the **U-Length** of a node sentence is its count of U-Grounding function
symbols; its **U-Depth** `Δ(s)` is its U-Length plus those of all its
ancestors; the tree's **U-Height** is the maximum U-Depth over its leaves.

A branch `β` is **`Positive(a,b)`** when some valuation `VAL` on `β`'s
parameters satisfies

- **I.** every new parameter `u` introduced at a node `s` has
  **`Val(u) ≤ b·2^{Δ(s)}`** (Eq. 19); and
- **II.** every node sentence `s` on `β` satisfies: **(a)** if `s` is `Π*₁` it
  has `App∀(a)` validity under `VAL`; **(b)** if `s` is `Σ*₁` it has `App∃(b)`
  validity; **(c)** if `s` is `Δ*₀` it is logically valid under `VAL`.

Two lemmas then do the work.

> **Lemma 1** (p. 23, `full`). For `a > b ≥ 1`, `Z` a `Normed(a,b)` system and
> `T` a `Z`-Based Deduction Tree whose U-Height is less than
> `Log₂ a − Log₂ b`, the tree `T` possesses **at least one `Positive(a,b)`
> branch**.

The proof is constructive: an algorithm `Probe(a,b,T)` walks down from the root,
choosing at each binary split the child whose sentence satisfies condition II
and, at each parameter introduction, assigning `VAL(u)` the **smallest** value
consistent with `Positive(a,b)` and with earlier assignments. Correctness is an
induction with **nine subcases (a)–(i)**: one for the case where the node
stores an axiom of `Z`, and one for each of the **eight** elimination rules of
§4.4. Case (c), bounded `∃`-elimination, is where the argument turns — `t` is
built from inputs no larger than `b·2^{Δ−L}` by at most `L` growth-function
applications, "where the **Double operation is the fastest available growth
function**", giving `Val(t) ≤ b·2^Δ`. That sentence is exactly where clause 2
of `Normed(a,b)` is consumed: admit multiplication and the bound fails.

> **Lemma 2** (p. 25, `full`). No `Positive(a,b)` branch of a `Z`-Based
> Deduction Tree can be **closed** — that is, it cannot carry both some `Υ` and
> its negation.

The argument turns on a fine point recorded in footnote 3: a branch can carry
`Υ` and its *strictly encoded* negation only when **both are `Δ*₀`**, because a
proper `Σ*₁` or `Π*₁` sentence has an unbounded quantifier to the left of every
other logical symbol, so `¬Υ` is then neither. And condition II-c makes every
`Δ*₀` sentence on the branch valid under `VAL` — so `Υ` and `¬Υ` would both be
valid, which is impossible. Obligation **O27**: the delicacy is in the
*negation*, and it must be stated, not inherited as a gloss.

> **Theorem 2** (p. 26, `full`). Semantic tableaux satisfies
> `θ`-Compactification **when `θ = 1/4`**.

Part (A) is proved in §5.2 by contradiction — a `Σ*₁` sentence `Φ` with a proof
`p` but a fallacious `App∃(p^θ·b)` interpretation yields a `Normed(p^θ·b, b)`
system `Z` for which Eq. (20) puts `(p, Z)` inside Lemma 1's hypothesis, so `p`
has a positive branch, which Lemma 2 says cannot close — contradicting that `p`
was a proof. Part (B) is Appendix B, "roughly a permutation of the ideas from
Part (A)'s proof — with the roles of the universal and existential quantifiers
now reversed".

> **Theorem 3** (p. 27, `full`). `IS_D(·)` is consistency preserving when `D`
> is semantic tableaux. *Immediate from Theorems 1 and 2.*

### 6.6 The three constants, and which way the inequality runs

Three distinct constants meet in Theorem 2's proof, and conflating them is the
easiest available error (obligation **O2**):

| Constant | What it is | Source |
| --- | --- | --- |
| **`1/5`** | the **coding density** — `U-Height(p) < (1/5) Log₂(p)` | `Willard2005` Eq. (20), from Appendix A's six-bit-byte encoding "as well as any other reasonable encoding methodology" |
| **`1/4`** | the value of `θ` **proved** for tableaux | Theorem 2 |
| **`1/3`** | the **ceiling** `θ` must stay below for Theorem 1 to apply | Definition 5 |

Density bounds `θ` from **below**, not above: a denser encoding permits a
*smaller* admissible `θ`. The relation is the window

> `1/d ≤ θ < 1/3`,  with `d = 5` here, and `θ = 1/4` chosen inside it.

`ADR-0001` originally recorded this as "`θ ≤ 1/5`", which inverts it; the
correction is drift **D6** and obligation **O3**. This was the C4 pilot's
principal finding and the reason the pilot existed.

**Checking the six-bit calculation.** In `Willard2001` p. 51 the formula
code is in base 64. Atomic symbols have leading bit 1. A numeral starts
with a symbol byte, then uses base-32 digits, each carried in a six-bit
byte with leading bit 0. The five payload bits do not change the byte size.
In Case 11 (p. 28, (34)–(39)) the value assigned to u is the sum of two
values each strictly below the old bound B. The new value is strictly
below 2B. Six additional bits raise ⌊β/6⌋ by at least one, so the new
bound is **at least** 2B. Equality of the two bounds is possible. The
strict inequality comes from the summands. Repeated squaring from 2
instead gives `2^(2^n)` and defeats the analogous bound on parameters
(Remark 4.5, p. 21). Obligation **O30**.

**Which quantity is counted?** `Willard1993-TR` p. 46 compares a
number i with its encoded form i* using the exponent 6/5. The 2001
calculation above counts actual bits. The 2005 inequality (20) bounds
U-Height using the logarithm of a proof code. `Willard2011` footnote 23
(printed p. 39) requires a code at least `32^J` for J function symbols,
equivalently at least 5J in log₂ units. Those last two comparisons concern
different statistics. The six-bit convention helps explain the numbers
without making the bounds interchangeable. The 2011 argument counts
at least 2J logical symbols to obtain its 5J bits. **O2**, **O33**, **D25**.

**Compression and proof size.** The calculation in Case 11 requires a
minimum increase in bit length. Making a code longer need not violate
that inequality. `Willard2005` Appendix A (p. 40) expressly extends the
claim to uncompressed encodings. So does `Willard2006a` pp. 15, 37 for
the Hilbert results. A claim
of analogous results does not verify the hypotheses for an arbitrary
recoding. **O51**, **D41**.

### 6.7 Why the boundary sits where it does

`Willard2005` Remark 4 (p. 21) is the strongest apparatus-independent statement in the
corpus. Definition 5's parts (A) and (B)

> "are **impossible to satisfy** when Part-2 of the definition of a
> `Normed(a,b)` system is expanded to allow for multiplication to appear as a
> **ninth** function symbol. This is intuitively because multiplication has a
> faster growth property than addition, which will **overwhelm** Definition 5's
> constraints."

The sentence that follows is stronger, and its ground must be carried with it —
it is **not** a consequence of the growth argument above but a corollary of a
separately cited theorem:

> "**Moreover, a Level(0-) styled semantic tableaux generalization of the Second
> Incompleteness Theorem in [68] implies that** no useful analog of Definition 5
> can be found for axiom systems recognizing multiplication as a total function,
> under any possible deduction method `D`, whether cut-free or otherwise."

`[68]` is `Willard2002a`. The apparatus-independence is therefore inherited from
a particular incompleteness theorem rather than read off the compactification
machinery, and it is only as strong as that theorem — whose relevant result,
`Willard2002a` Theorem 6.4, is `sketch`.

Remark 3 adds why the *level* boundary falls where it does: `Tab-Π*₂` and
`Tab-Σ*₂`-List deduction defeat the programme "because their deductive methods
**do not satisfy** Parts (A) and (B) of Definition 5's requirements", so "some
significant generalizations of the Second Incompleteness Theorem take place at
**exactly the level where Definition 5's formalism becomes no longer
applicable**."

Two distinct claims live here and should not be run together. That
`θ`-Compactification **fails** once multiplication is admitted is Willard's own
growth argument about Definition 5. That **no useful analog** of it exists under
any apparatus whatever is inherited from `Willard2002a`, and carries that
paper's proof status.

### 6.8 The other apparatuses

`Willard2005` Theorem 4 (p. 28, `full`) shows `Tab-U*₁-List` is
`θ`-Compactified at `θ = 1/4`, by induction over the proof list reducing to
Theorem 2; Theorem 5 (p. 29, `full`) is the corresponding preservation result
and the paper's main positive theorem.

Remark 1 (p. 20, `stated-only`) asserts that Theorem 1's machinery also covers
the **cut-free sequent calculus**, **Herbrand deduction**, **`Tab-Q*₁-List`**,
and a `Q*₁`-restricted variant of **Hilbert** deduction — "although we will not
have the page space to do so". That is four apparatus claims, all `stated-only`, and the last of them
is the only place in the corpus where a Hilbert-style method is claimed for the
tableaux-line engine. Obligations **O4**, **O67**, **O80**.

### 6.9 The minimal-counterexample method

Four preservation results are proved directly, by **minimal counterexample**,
rather than by `θ`-Compactification (§6.4). Three of the four systems are on the
Hilbert line; the fourth — `Willard2001`'s `IS(A)`, registry
**`SJAS-Tableaux-Level0`** — is **semantic tableaux**. So the corpus's two
preservation engines divide by *method*, not by line. (This section was headed
"The Hilbert line's engine" until 2026-09-04; obligation **O7** and the C16 R5
walk both flagged the mismatch against its own table.)

| System | Theorem | Status | Hypothesis on the base theory | Mechanism |
| --- | --- | --- | --- | --- |
| `ISREF(A)` | `Willard2001` Thm 3.4 (p. 13) | `full` | `A` **regularly consistent** (below) — the paper defines that condition and "consistency preserving" together, on p. 12 | minimal-`i` triple `(Ψ, p, i)` |
| `IS(A)` | `Willard2001` Thm 4.3 (p. 20) | `full` | `A` **regularly consistent**: `Prf_A(x,y)` has a `Δ⁻₀` encoding **and** the Group-2 axioms are valid in the standard model for every `Π⁻₁` sentence (`Willard2001` p. 12) | `A` regularly consistent ⟹ `IS(A)` consistent |
| `ISCE(A)` | `Willard2006a` Thm 3 (p. 6) | `full` | `A` consistent, `Π⁻₁` theorems standard-model-valid, `HilbPrf_A` `Δ⁻₀`-encodable | as Thm 3.4, with additive naming |
| `IQFS(β)` | `Willard2016` Thm 6.7 (p. 24) | `full`, **conditional** | `β` consistent with `IQFS`'s Groups 0–1 (`Willard2016` Def. 5.2, §6.1's second row) | on Conjecture 6.6 (p. 24, `stated-only`) |

**Two roles of the base.** Regular consistency in `Willard2001`
requires both the encoding and validity conditions on the input A.
In `Willard2011`, Σ^ξ₁ completeness concerns provability in the fixed
base B^ξ. It goes beyond truth of the axioms. The method and its coding
are separate components of ξ. See the comparison in §6.1 and **D24**.

`Willard2016`'s conditionality must be carried **wherever the result is used**,
not only where it is introduced (obligation **O66**). Theorem 6.7 is a full
proof of a conditional statement; Conjecture 6.6 is `stated-only`; and
`Willard2020` §8 nevertheless draws a strong consequence from it. §9.2 states
what the appendix's evidence does and does not establish.

### 6.10 The 2011 unification: one engine for every configuration

`Willard2011` p. 2 says that its Theorems 5.9, 5.11 and 6.6 identify "common
components that unite these four paradigms", meaning those of `Willard1993`,
`Willard2005`, `Willard2006a` and `Willard2009`. This is Willard's own single
statement of the subject. It replaces the separate preservation theorems of
§6.5 and §6.8 by one theorem with a condition on the configuration.
Obligation **O106**.

**The parameters.** A **generic configuration** is a 5-tuple
`ξ = (L^ξ, Δ^ξ₀, B^ξ, d, G)` (Definition 3.4, p. 9). Its parts are a language,
its bounded-formula class, a base axiom system, a deduction method and a
method of encoding proofs. An **R-View** `θ` is any r.e. set of `Π^ξ₁`
sentences, true or not, and `RE-Class(ξ)` is the set of all of them (p. 15).
Good(N) is that of §6.2. For a set `θ` the measure `♯(θ)` is the largest `N`
at which every sentence of `θ` is Good(N), and `∞` if there is no largest
(Definition 4.4, p. 13).

**The stability conditions.** Each limits what a short proof can establish,
even from false assumptions. Let `θ` be any member of `RE-Class(ξ)`, and let
`p` prove `Υ` from `θ ∪ B^ξ` with `Log(p) ≤ ♯(θ) + 1`.

| Property of `ξ` | If `Υ` is | then | Source |
| --- | --- | --- | --- |
| **A-stable** | `Π^ξ₁` | `Υ` is Good(½·`♯(θ)`) | Def. 5.1, p. 16 |
| **E-stable** | `Σ^ξ₁` | `Υ` is Good(½·`⌊Log(p)⌋` − 1), hence also Good(½·`♯(θ)`) | Def. 5.3, p. 16 |
| **EA-stable** | either | both conditions hold | Def. 5.5, p. 17 |
| **0-stable** | `Δ^ξ₀` | `Υ` is true in the standard model | Def. 5.10, p. 19 |

A-stability implies 0-stability, and so does E-stability (Lemma C.1, p. 35,
`full`).

**The self-referential axiom.** `SelfCons^k(β, d)` is a `Π^ξ₁` sentence. It
says that `β` with this very sentence added has no proofs of both a `Π^ξ_k`
sentence and the `Σ^ξ_k` sentence that is its negation (Definitions 5.6–5.7,
p. 17). For `k ≥ 2` it is typically too strong to support an evasion. Already
at `k = 1` it says more than that `0=1` has no proof (Remark 5.8, p. 17).

> **`Willard2011` Theorem 5.9** (p. 18, `full`). If `ξ` is EA-stable, then
> `B^ξ + SelfCons¹(B^ξ, d)` is self-justifying.

> **Theorem 5.11** (p. 19, `full`, proved in Appendix C, pp. 35–36). If `ξ` is
> 0-stable, then `B^ξ + SelfCons⁰(B^ξ, d)` is self-justifying. By Lemma C.1
> this covers A-stable and E-stable configurations.

*How 5.9 is proved.* Let `Φ` be the `SelfCons¹` sentence and suppose the
system is inconsistent. Take the opposing proofs of some `Υ` and `¬Υ` that
minimize the largest of the four codes involved. The logarithm of that maximum
is exactly `♯(Φ) + 1` (Eq. 24, p. 19). Both proofs are therefore short enough
for the A- and E-conditions with `θ = {Φ}`, which make both `Υ` and `¬Υ`
Good(½·`♯(Φ)`). A sentence and its negation cannot both satisfy the same
goodness condition. This is the minimal-pair argument of §6.4 with one measure
in place of two envelope sizes, so the comparison at small `m` discussed there
(**O1**) does not arise.

**From one base to every true input.** Lemma 6.1 (p. 20) says that adding an
r.e. set of *true* `Π^ξ₁` sentences to `B^ξ` preserves each of the four
properties. Its status is `sketch`. Appendix B (pp. 33–34) proves the 0-stable
case and "has omitted proving" the other three "for the sake of brevity",
indicating the changes. The next two theorems have complete printed proofs,
but their EA-stable halves use one of the omitted cases. Write
`G^ξ_k(θ) = θ ∪ B^ξ ∪ SelfCons^k([θ ∪ B^ξ], d)` (Definition 6.2, p. 20).

> **Theorem 6.3** (p. 21, `full`). `G^ξ_k(θ)` is consistent whenever every
> sentence of `θ` is true in the standard model, for `k = 1` when `ξ` is
> EA-stable, and for `k = 0` when `ξ` is A-stable, E-stable or 0-stable.

> **Theorem 6.6** (p. 22, `full`). Let `(B, D)` be an axiom system and
> deduction method whose `Π^ξ₁` theorems are all true in the standard model.
> If `ξ` is EA-stable, some r.e. self-justifying system proves all those
> theorems and recognizes its own Level(1^ξ) consistency. If `ξ` is A-stable,
> E-stable or 0-stable, the same holds with Level(0^ξ).

`B` and `D` need not be the base or the method of `ξ`. Their theorems enter
through the Group-2 schema of §5.1 (Definition 6.5, p. 21). Theorem 6.10
(p. 24, `full`) replaces that schema by one sentence, at the price described
in §5.6.

**What still has to be proved for each system.** These theorems relocate the
combinatorial work of §6.5 and do not remove it. Someone must show that the
given configuration is stable. Appendix D gives four examples. The totality,
stability and level columns below are those of its Table I (p. 50).

| Configuration | Deduction method | Type-A | Almost-M | Stability | Level | Evidence for the stability claim | Earlier system |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ξ^R` | Herbrand-style, or resolution | yes, with a caveat (fn. 35) | yes | E-stable | Level(0^R) | `stated-only`: "can be proven … by a generalization of [68]'s analysis techniques" (fn. 33, p. 49) | `Ax-3`, `Willard2009` |
| `ξ*` | semantic tableaux | yes | no | EA-stable | Level(1\*) | `full`: Theorem D.4 (p. 43), using Fact D.3 (p. 42) and so `Willard2005` Lemmas 1–2 | `Willard2005` §5 |
| `ξ**` | `Tab-U*₁` | yes | no | EA-stable | Level(1\*) | `stated-only`: by "natural generalization" of the `ξ*` proof (p. 45) | `Willard2005` §5.3 |
| `ξ⁻` | Hilbert, unrestricted modus ponens | no | no | EA-stable | Level(∞⁻) | `stated-only`: "via an analog of Section D-2's treatment of `ξ*`" (p. 46) | `ISCE`, `Willard2006a` Thm 3 |

None of the four is Type-M. So the paper proves the unifying theorems, given
Lemma 6.1, and proves their stability premise only for `ξ*`. For `ξ**` and
`ξ⁻` the earlier papers prove results of their own (§6.8, §6.9). Do not carry
the `full` of Theorem 6.6 over to a configuration whose stability is only
asserted.

Willard reads the table as a trade-off: as the "deduction methods increase in
strength, these configurations have their ability reduced to recognize the
totality of the addition and multiplication operations" (p. 49). The paper
calls the rows `ξ^R`, `ξ**` and `ξ⁻` maximal. An alternative can improve on one
of them in one column only by being weaker in another. The row `ξ*` is
"strictly weaker" than `ξ**` (p. 50).

**The level of `ξ⁻`.** Theorems 5.9, 6.6 and G.3 give Level(1) for it. Table I
enters Level(∞⁻), and the paper neither defines that entry nor proves it. This
document claims only Level(1). Drift **D87**.

**Translational reflection.** By Löb's Theorem and its analogues for weak
systems, `α` cannot prove `∀p [Prf_{α,d}(⌜Ψ⌝, p) ⇒ Ψ]` for all `Π^ξ₁`
sentences `Ψ` at once. The abstract calls the following substitute the paper's
"perhaps single most surprising new result".

> **Theorem 6.12** (p. 26, `full`). Let `ξ` be EA-stable and let
> `α = B^ξ + SelfCons¹(B^ξ, d)`. There is a translation `T`, sending each
> `Π^ξ₁` sentence `Ψ` to a `Π^ξ₁` sentence `Ψ^T` equivalent to it in the
> standard model, such that `α` proves `∀p [Prf_{α,d}(⌜Ψ⌝, p) ⇒ Ψ^T]` for
> every such `Ψ`.

Here `Ψ^T` says that `¬Ψ` has no proof from `B^ξ`. The equivalence with `Ψ`
holds in the standard model but, as fn. 15 (p. 27) says, "not also equivalent
from the perspective of the system" `α`. So this is not the ordinary reflection
principle. Theorem E.1 (p. 51, `full`) marks its limit. An extension of `B^ξ`
that cannot verify its own consistency under `d` cannot prove the principle
for any such translation.

**What the unification leaves out.** The four paradigms and the four
configurations do not match one to one. `Willard2005` supplies two of them,
and `Willard1993` has none of its own (**D21**). The paper imports the
`Normed` lemmas and the definition of `Tab-U*₁` from 2005 without repeating
them. It omits the Continuous Expansion and Infinitely Far-Reaching properties
of `Willard2006a` (**D36**). It gives no configuration for the simulated-real
systems of §8.2, and `IQFS` came later (§9.2).

---

## 7. The boundary and the negative side

A size estimate for one construction need not accompany a proof of
impossibility. In `Willard2001` Theorem 7.2 (pp. 38–39), (68) supplies
provability of Θ. The metatheorist takes a proof code m and uses the
truth of the bounded proof predicate, together with α’s arithmetic
hypotheses, to infer (69). This yields (70), provability of ¬Θ, without
giving a numerical bound on both derivations. Compare §7.3, where
an explicit short proof does figure in a negative argument. The type
of evidence depends on the proof (**O37**).

### 7.1 The tableaux boundary and the Paris–Wilkie question

In 1981 Paris and Wilkie asked whether `IΣ₀` satisfies the Second
Incompleteness Theorem for cut-free deduction. The corpus answers it in **two
opposite directions**, and both answers are Willard's (obligation **O62**).

`Willard2002a` supplies the affirmative-for-incompleteness half:

> **Theorem 3.4** (p. 11, `full`) — `Q + V` is consistent, for an explicitly
> constructed `Π₁` sentence `V`.
>
> **Theorem 3.5** (p. 11, `full`) — **no consistent finite extension `α` of
> `Q + V` can prove its own semantic tableaux consistency.**
>
> **Theorem 5.2** (p. 21, `full`) — the same for **infinite** systems with the
> Conventional Deciphering Property.
>
> **Theorem 5.4** (p. 22, `full`) — with `W = V ∧ V₆`, no `ω`-consistent finite
> extension of `Q` can prove the non-existence of a tableaux proof of the
> invalid `Σ₁` sentence `¬W` from itself.
>
> **Theorem 6.4** (p. 25, `sketch`) — any consistent extension of `IΣ₀` with
> the Conventional Deciphering Property cannot prove the non-existence of a
> tableaux proof of `0 = 1` from itself.

**Which "Conventional Deciphering Property".** Both uses above are
`Willard2002a`'s, its **Definition 5.1** — that every finite subset of `α`'s
axioms is recognised by `α` itself. `Willard2004`'s **Remark 1** attaches the
same name to a different condition: a `Σ*₀` sentence `Test(n)` true exactly of
the Gödel numbers of `α`'s axioms. The two are not the same property and no
paper relates them, so the name is never to be written here unqualified (drift
**D31**, finding F2; stated 2026-09-05).

`Willard2007-APAL` extends this from the textbook axiomatization to the
Wilkie–Paris one:

> **Theorem 6** (p. 29, `full`) — every consistent extension of `T-1` **or
> `T-2`** is unable to prove a theorem asserting its own semantic tableaux
> consistency.

Its route is **Passive Induction** (§4.5), which is both simpler than
`Willard2002a`'s argument and, unlike it, covers both induction schemes.

### 7.2 Why multiplication is the trigger

Willard says three times, in three papers, that the negative proofs break at
exactly the point where multiplication stops being a total function — and each
time he names the *specific lemma* that dies.

`Willard2000-TAB` §5:

> Many readers will smile with amusement when they learn **the true reason**
> that the Semantic Tableaux version of the Second Incompleteness Theorem
> breaks down when Multiplication is changed from a total function into a
> 3-way relation. It is essentially that **Lemma 8 and its short proof then
> become no longer valid.** … **Without it, our proof … collapses entirely!**

`Willard2002a` §7 says the same of its Lemma 4.7 — "and its *seemingly trivial*
short 3-paragraph proof" — adding that "all the other successive stages of our
proof will **collapse in a one-by-one, step-by-step manner**". `Willard2004`
p. 4 says it of its own construction. In each case the dying lemma is the one
that builds `u₀ = 2`, `u_{i+1} = u_i·u_i` in `O(n)` nodes.

So the growth device of §5.3 is not merely how the affirmative systems are
built: **it is what the negative proofs consume.** The two halves of the corpus
are two readings of one observation, and `Willard2005` Remark 4 (p. 21, §6.7) closes
the circle by showing the affirmative engine is impossible on the other side of
the same line. Obligation **O76**.

**But it is fatal to *reflection*, not to consistency-preservation.**
`Willard2001` §6 asks whether an analogue of `IS^λ(A)` could recognize
multiplication as a total function, and answers "quite surprisingly both
affirmative and negative" (printed p. 36). `ISM(A)` — Group-3 built on Eq.
(61)'s wider gap `y·Log₂(x+2) < Log₂(z)` — recognizes multiplication as total
and *is* consistency-preserving: "if `A` is regularly consistent then so will
`ISM(A)` be consistent, by a routine generalization of Section 5's proof of
Theorem 5.1". What it cannot do is prove the flat
`∀y ¬SemPrf_{ISM(A)}(⌈0 = 1⌉, y)`, because (61)'s gap is too wide. The two
systems "have quite different philosophical and epistemological implications,
although the strictly formalistic mathematical proofs of their consistency are
virtually identical". So the collapse Remark 4.5 describes is `ISMULT(A)`'s
(§8's negative control), and what multiplication kills outright is Thm 7.3's
canonical reflection — `XIS^λ(PAX)` is inconsistent for every `λ`. Obligation
**O31**.

Earlier statements of the same point are in `Willard1993` pp. 328–331 and
`Willard2001` Remark 4.5 (p. 21), the latter localising the failure precisely:
`ISMULT(A)` satisfies an analogue of the `++` invariant but has **no analogue
of Lemma 4.2**, because "multiplication allows a sequence of parameters
`u₀, u₁, …, u_n` to grow at a *very much, much faster rate*".

**Two explanations of the obstruction.** `Willard1993` p. 328 already
links the duplicated variable in x·x to diagonalization in an informal
storage argument (**O9**). In the report, Lemma 12.1 (printed p. 32,
sketch) uses multiplication totality to obtain local Π₁ reflection as
theorems of INVALID.2. The proof of Proposition 6 must still bridge the
difference from Proposition 5, where reflection was axiomatic. In contrast,
`Willard2005` Remark 4 (p. 21) describes how adding multiplication to
the signature overwhelms the compactification bounds. The failure of a
sufficient criterion alone would not prove inconsistency. **O14**.

### 7.3 The negative controls

The following comparisons test which changes can invalidate a positive
result. Each comparison depends on its own hypotheses.

**Axiom versus theorem.** `Willard2005` Theorem 6 (p. 34, `full` as printed,
resting on Lemma 3, a `sketch`): `NS^{k,m}_D(PA+)` is **inconsistent** for `k`
above a threshold. It differs from the consistent `IS_D(PA+)` only in holding
`Υ(k,m)` as an axiom rather than proving it (§5.4). The proof exhibits an
explicit **seven-step `Tab-U*₁-List` proof `W`** of the Gödel sentence
`℧(k−1,m)`, short enough that its own existence is precluded by what
`℧(k−1,m)` asserts. Remark 8 lists three strengthenings. The theorem's
parenthetical claim that it "will actually generalize for all cut-free
deduction methods such as semantic tableaux or Herbrand deduction" (p. 34) is
`stated-only`.

**One printed step does not follow** (drift **D85**). Step (31) is derived from
the Group-3 instance (30) because `CheckProof(⌈℧(k−1, m)⌉, p, q)` "is logically
equivalent to Equation (30)'s curly bracket expression" (p. 35). By
Definition 6, though, `q` proves "`℧(k−1,m)` is provable", while (30) concerns
proofs of `¬℧(k−1,m)`, which also carries the length bound and the
substitution. A proof proves one sentence, so the two conditions never hold
together. A related argument appears in a different setting in `Willard2007-APAL`
Lemma 7 (p. 24, `full`), for `T-i` under semantic tableaux, has its checking
proof prove its Gödel sentence's **negation**, closing three bounded facts by
Lemmas 4–6 (`sketch`, `sketch`, `stated-only`). Lemma 3 reaches Theorem 6 through Corollary 1 and Lemma 4, and
its bound is far stronger than Corollary 1 needs.

**Scope of the negative control.** Page 37 contrasts the particular
Σ*₁ family Υ(k,m) with the extension by a true Π*₁ sentence Ψ under the
hypotheses of Theorem 5, including truth of A’s Π*₁ theorems. Theorem 6
does not quantify over all true Σ*₁ sentences. In both constructions the
Group-3 reference must change with the extra axiom. **O99**.

**Multiplication.** `Willard2001`'s `ISMULT(A)`, and `Willard2020`'s
`IS^M_Tab(β)`.

**LEM as logical axioms.** `Willard2020` Theorem 4.5 (PDF p. 13,
`sketch`) asserts that `IS_Xtab` fails to preserve consistency. It
further claims automatic inconsistency whenever β proves the usual
Π*₁ associativity, commutativity, distributivity and identity properties.
The proposed explanation is that admitting `φ ∨ ¬φ` as a logical axiom
allows efficient proof composition (§4.5). See O105 below for the
qualification on the stronger assertion.

The apparatus already appears under the name **tableaux proof with cuts**
in `Willard1993-TR` printed p. 33. The TR's p. 36 parenthetical says
ZF under that definition *can be viewed as* performing Gentzen-style
cuts. It stops short of a general identification of LEM as axioms
with cuts (drift **D42**). Obligation **O55**.

**The intervening step for Xtab.** In `Willard2020-LFCS`, Appendix B
(printed pp. 283–284, PDF pp. 16–17), a regular base is consistent,
takes the U-Grounding operations as total, proves the true Δ*₀ sentences
and verifies the specified Π*₁ algebraic laws. Definition 4 requires
Φ at 0, 1 and 2, closure under the graph ψⱼ of the growth operation
(11), and downward closure (12). Theorem 3 asserts such a Locally-J-Closed
predicate for each fixed J ≥ 1. Its proof is deferred (`stated-only`).
Willard’s explanation runs from excluded middle as logical axioms to the
Linear-Sum Effect, then to compressed use of intermediate closure results
in the definable-cut diagonalization. Footnote 7 says local 1-closure
suffices. This supplies the motivation behind ⊙, not a completed proof
(**O48**).

**Arithmetic discrepancy in that account.** The chapter gives
`ω₀(x) = x²` and `ω_{j+1}(x) = 2^{ω_j(2·log₂(x+1))}`. It also claims
`ω₁(x) ≥ x^x`. At x = 63 the logarithm is exactly 6, so the recurrence
gives `2^144 < 2^315 < 63^63`. This refutes the printed lower bound.
The 2007 checking-proof estimate in contrast uses fixed iterations of
`p^floor(log₂ p)`. The first LFCS function with floor rounding dominates
this for p ≥ 2. The numerical comparison needs no `x^x`. See **D82**, **O101**.

**What Theorem 3 supplies (editorial).** As printed, (11) reads
`∀x∀y ((ψ_J(x,y) ∧ Φ(x)) → Φ(y))`. Set Φ(x) to x = x. The three base
instances hold and both (11) and (12) have the theorem y = y as consequent.
This proves the literal Theorem 3 independently of the growth bound.
Willard supplies no proof there, hence the source status above.

In `Willard2001` Appendix A (pp. 45–47), local totality requires outputs
within the cut. Its analogue here would require
`∀x (Φ(x) → ∃y (ψ_J(x,y) ∧ Φ(y)))`. Equation (11) supplies no such y.
The [follow-up analysis](review/lfcs-growth.txt) separates the two
conditions by a model and traces the remaining Xtab proof obligation.
Theorem 2 remains unresolved by this check. **O102**, **G42**.

**Which weak basis supplies witnesses?** The 2001 Successor-Regular
hypotheses on p. 45 include PA's Π⁻₁ theorems. Page 46 gives the cut
formulas (79)–(81) and illustrates the first step in footnote 17.
On p. 47, (85) uses local Ω₁ on J₂ in the Hilbert argument (A.2,
`sketch`). In the Hájek–Pudlák convention the p. 45 recursion prints
`i > 0`, leaving the step to ω₁ unspecified. The comparison in D82
explicitly extends that step to i = 0. **O103**.

The independent [reconstruction](../refinement/local-totality/README.txt)
gives local totality on J₂ under those stronger arithmetic assumptions.
Its §6a checks J₃ in (82) and the continuation by repeated bit lengths.
It obtains the arithmetic in (85) at every fixed index ≥ 2 for that
sequence. In the earlier model J₂ consists exactly of the standard
integers.

A second [proof with elementary arithmetic](../refinement/local-totality/elementary.txt)
uses addition, conditional laws for products and the binary logarithm
recursions. It first shrinks the starting region and then applies the
quotient tests. At each fixed level the lower-level witness is an
exponent realized inside the preceding region. Starting on the whole
domain can [fail even with the product estimates](../refinement/local-totality/omitted-heights.txt).
A quotient test can succeed over an interval of lengths that omits
the one height the graph requires.

For a concrete bounded graph satisfying (10), the
[separating example](../refinement/local-totality/basis.txt) shows that
the regularity clauses on LFCS p. 283 alone need not yield a provable
cut with local totality. A different graph can change that conclusion.

**How much freedom does (10) allow?** If one can choose the bounded
formula subject only to standard correctness, a [different graph](../refinement/local-totality/representations.txt)
has provable local totality and uniqueness on a definable cut using
only finitely many true closed calculations. It can return the last
verified value when the arithmetic checks stop. A refinement ensures
successor closure of the cut. Even an increasing variant can revert
to successor. These results do not ensure enough
room for an actual checking proof. **O104**.

**Test of Theorem 2 and Theorem 4.5 (editorial).** Under Definition 3,
one sound β with an inconsistent image suffices to disprove consistency
preservation. The additional automatic-inconsistency clause concerns
*every* β satisfying the stated algebraic hypothesis. On LFCS p. 276
any finite Group 1 proving the true closed bounded sentences is
permitted. The proof and pair tests are specified by boundedness and
the syntactic relations they indicate.

The independent [fixed-basis argument](../refinement/local-totality/fixed-basis.txt)
tests the reading that permits every such choice correct on ordinary
proofs. It fixes a finite Group 1 with a conditional logarithm law,
uses the [six-bit tree format](../refinement/local-totality/compact.txt)
of `Willard2005` pp. 39–40, and reads the bit length of a positive
proof word p by L(p)+1. A finite sound algebraic β with a sufficiently
large finite table of sums and products gives a standard model of
all four groups. Its table limit names the input in Group 2. With the same Group 1 and coding,
the sound input of PA's Π*₁ theorems gives an inconsistent image by
the [proof-checking argument](../refinement/local-totality/proof-codes.txt)
and its six-bit version. Thus the first claim holds for this mapping
and the stronger clause fails on that reading. **O105**.

This construction does not identify a particular historical proof
checker. The narrower question of what internal arithmetic or coding
assumptions the contemplated reduction uses remains open here
(**G42**). The source status of Theorem 4.5 remains `sketch`.

### 7.4 The axiomatization line: one theory, opposite properties

`Willard2009` holds the theory fixed and varies **only the axiomatization**.
`Ax-1`, `Ax-2` and `Ax-3` prove **the same theorems** (Theorem 1, p. 6,
`sketch` — and the premise of everything that follows), and yet:

| System | Herbrand | Semantic tableaux |
| --- | --- | --- |
| `Ax-1`, `Ax-2` (= `T-1`, `T-2`) | **threshold** — **not a Willard result**: `Willard2009` p. 18 credits Adamowicz–Zbierski [1,3] and Salehi [33]. No status is recorded here, because this document's statuses are read off Willard's own witnesses | **threshold** — `Willard2007-APAL` Thm 6 (p. 29), `full` |
| **`Ax-3`** | **anti-threshold** — `Willard2009` Thm 4 (p. 14), `full` | **threshold** — `Willard2009` Thm 5 (p. 29), `sketch` |
| `Ax-4` | anti-threshold — `Willard2009` Lem. 6 (p. 26), `sketch` | threshold — `Willard2009` Lem. 5 (p. 24), `sketch` |

`Willard2007-APAL` Theorem 6 concerns **semantic tableaux only** — "unable to
prove a theorem asserting its own *semantic tableaux* consistency" — and belongs
in that column alone. The corpus supplies no Willard proof for the
`Ax-1`/`Ax-2` Herbrand cell.

**Where these four systems sit in §8's matrix.** All four axiomatize the same
theory, `IΣ₀`, so they share its theorems — but they differ on the coordinate
§3.1 measures, which is *how* totality is held. `Ax-1` and `Ax-2` are the
textbook and Wilkie–Paris axiomatizations, with multiplication total in the
ordinary way, and they are therefore the systems occupying §8's **Type-M** row
under both Herbrand and tableaux. `Ax-3` and `Ax-4` prove the totality
sentences without taking any of them as axioms, which is precisely §3.1's
**Type-Almost-M**, and they occupy that row. This is why one table here
corresponds to two rows there.

The explanation is that the three systems **cannot prove that they are
equivalent**. `Willard2007-APAL` p. 3 states it: "these three systems will be
unable to formally recognize that they prove the same set of theorems (although
they actually do generate identical sets of theorems)." The equivalence itself
(`Willard2009` Theorem 1) is `sketch`. This evades by **re-axiomatising, not by
weakening** — the one place in the corpus where nothing is given up
(obligation **O61**).

Two cautions. **Theorem 5 is the counterweight**: the same `Ax-3` that evades
the Herbrand effect **obeys** the tableaux one, and quoting Theorem 4 without
it misrepresents the result as a general evasion (obligation **O64**). It is
`sketch`. And the sharpest form of the thesis survives only in the **conference
witness**: `Willard2006-WoLLIC` p. 10 states that `Diag(1)` and `Diag(2)` are
**provably logically invalid** while `Diag(3)` is valid — the same diagonal
construction failing and succeeding under logically equivalent axiomatizations.
The journal version drops it (drift **D47**, obligation **O69**).

### 7.5 The Level dial

Fix Type-A and tableaux; vary what Group-3 quantifies over (§5.2).

> **`Willard2004` Theorem 1** (p. 6, `full`). There is a `Π*₁` theorem `W` of
> PA such that no consistent **finite** `α` containing `W` in the U-Grounding
> language — hence with Addition total — can recognize its own **Level(2+)**
> tableaux consistency.

With `Willard2002c`'s Level(1) positive result — **Theorem 2 (p. 11, `full`)**:
`IS-1(·)` is consistency preserving, the corpus's first Level(1) system — this
brackets the boundary in what `Willard2004` §1 calls a "**very narrow** gap".
Theorem 2 there assumes that `A` together with the Group-1 schema is
consistent, and "consistency preserving" has that sense.
Remark 1 trades the finite-cardinality hypothesis for the Conventional
Deciphering Property (`stated-only`). Theorem 2 (p. 8, `sketch`) gives the
companion `Π*₂`/`Σ*₂` negative at Level(0−) under `Tab-ℜ-List`.

This is the only dial in the corpus whose negative half is *proved*. Even so,
its proof defers the `T* ≤ N²` step to "a longer version of this paper", in a
footnote that says in terms that it "**should not be considered a formal
proof**" (gap **G35**).

### 7.6 What the negative side does not establish

The negative results have the following limits.

**Deferred proofs.** `Willard2004` defers four obligations to a longer version
that has not been located — the `T* ≤ N²` bound, Lemma 7's formal proof, Theorem 2's
derivation, and Theorem 3's PROBE construction (**G35**). `Willard2000-TAB`
Lemma 1 refers to an "unabridged version" holding an infinite-cardinality
strengthening of its Theorem 4 and generalizations to Herbrand deduction, the
cut-free sequent calculus and **resolution** (**G30**, accepted at C12 after
the nachlass search found nothing). These are open, not discharged by the
journal forms.

**Three deferred arguments.** `Willard2005-TAB` defers the Δ*₀ compression
analysis for multiplication and division (Lemma 1, p. 8), the derivation
of successor totality from (13) (Theorem 4, p. 10), and the translation
from Tier(1)^⊕ to Tier(1) (Theorem 7, p. 13). `Willard2006b` Theorem 3
sketches the translation. The other two deferrals still stand. **O93**, **G37**.

**Proof status.** Of the governing negative results, `Willard2002a` Thms 3.5,
5.2, 5.4, `Willard2004` Thm 1 and `Willard2007-APAL` Thm 6 are `full`; but
`Willard2002a` Thm 6.4, `Willard2004` Thm 2, `Willard2009` Thm 5 and
`Willard2020` Thm 4.5 are `sketch`.

**Apparatus generality.** `Willard2002a` p. 5 claims the negative results
generalize to Herbrand deduction, resolution and the cut-free sequent calculus,
subject to replacing `V` by an apparatus-specific `V_d`. Keep that negative
claim separate from the affirmative extensions proposed in `Willard2001`
Remark 5.6, `Willard2005` Remark 1 and `Willard2020` §8 (§4.6).

---

## 8. The result matrix

[`concordance/result-matrix.md`](concordance/result-matrix.md) carries the same
grid with its per-cell derivations. The shape is:

| Profile ↓ / Apparatus → | Hilbert | Tableaux | TabList | Herbrand | Xtab |
| --- | --- | --- | --- | --- | --- |
| **Type-M** | **−** Pudlák/Solovay | **−** `sketch` / `full` | — | **−** *not a Willard result* (§7.4) | — |
| **Type-A** | **−** by Solovay `∗` | **+** Level(0−) and Level(1) `full` | **+** Level(1) `full` | **+** extensions `stated-only` | **−** `sketch` |
| **Type-S** | **−** Solovay `∗`, *cited, unpublished* | not studied | — | — | — |
| **Type-NS** | **+** Level(0−) by naming convention, §5.5; **+** Level(1) `Willard2011` `ξ⁻`, `stated-only` | — | — | — | — |
| **Type-Almost-M** *(off-lattice, §3.1)* | — | **−** `Ax-3`, `sketch` | — | **+** Level(0−) `Ax-3` `full`; **+** Level(0^R) `Willard2011` `ξ^R`, `stated-only` | — |

### 8.0 The twelve populated cells, with their third coordinate and source

The grid projects five axes onto two. A third coordinate (§5.2’s consistency **level**
is the axis a two-dimensional picture cannot show). The table below restores
it, and gives each cell the paper, numbered item and page that bears its proof
status, so that a cell can be read off rather than chased. Every populated cell
of the grid appears here exactly once; a cell not listed is empty, for the
reasons in §8.2.

| Profile | Apparatus | Consistency notion | Sign | Status | Source |
| --- | --- | --- | --- | --- | --- |
| Type-M | Hilbert | Level(0−), Hilbert | **−** | `cited`, never published | Pudlák 1985 as generalised by Solovay `∗`; the corpus's most formal presentation is `Willard2006a` pp. 4–5, Theorem 2 (§2.4) |
| Type-M | Tableaux | Level(0−) | **−** | `sketch`, and `full` for the two `IΣ₀` axiomatizations | `Willard2002a` Thm 6.4 (p. 25, `sketch`) — the Paris–Wilkie question; `Willard2007-APAL` Thm 6 (p. 29, `full`) for `T-1`/`T-2` = `Ax-1`/`Ax-2` (§7.1, §7.4) |
| Type-M | Herbrand | Herbrand consistency | **−** | **no status recorded** — see right | **Not a Willard result.** `Willard2009` p. 18 credits Adamowicz–Zbierski [1,3] and Salehi [33]; the corpus supplies no Willard proof (§7.4), and this document assigns statuses only to Willard's own witnesses. The systems concerned are `Ax-1`/`Ax-2` |
| Type-A | Hilbert | Level(0−) and above | **−** | `cited` | Solovay `∗` (§2.4) a fortiori: Type-A proves successor totality, giving hypothesis (A). The theorem still requires (B) and the ambient assumptions |
| Type-A | Herbrand | λ-reflection extension and Level(1) | **+** | `stated-only` | `Willard2001` Remark 5.6 (p. 34) proposes changing the method inside Group-3. Theorem 5.1 itself treats tableaux at λ = 3/4. `Willard2005` Remark 1 (p. 20) asserts preservation for the Level(1) construction with Herbrand deduction |
| Type-A | Tableaux | Level(0−) and **Level(1)** | **+** | `full` | `Willard2001` Thm 4.3 (p. 20) for `IS(A)` at Level(0−), assuming regular consistency. At Level(1), `Willard2002c` Thm 2 (p. 11, `full`) for `IS-1(A)`, assuming `A` with the Group-1 schema is consistent; `Willard2005` Thm 3 (p. 27, `full`) for `IS_D(A)`, from Thm 1 (p. 19) and Thm 2 (p. 26); `Willard2011` Thm 6.6 (p. 22, `full`) for `ξ*`, from Thm D.4 (p. 43, `full`), §6.10 |
| Type-A | TabList | **Level(1)** | **+** | `full`; the `ℜ = Π*₁ ∪ Σ*₁` strengthening only `sketch` | `Willard2005` Thm 5 (p. 29, `full`) for `Tab-U*₁-List`, via Thm 4 (p. 28, `full`); `Willard2004` Thm 3 (p. 8, `sketch`) for `Tab₁List` (gap **G35**) |
| Type-A | Xtab | Level(1) | **−** | `sketch` | `Willard2020` Thm 4.5 (PDF p. 13, `sketch`), as asserted in the source. See §7.3, O105 and G42 for scope. |
| Type-S | Hilbert | Level(0−), Hilbert | **−** | `cited`, unpublished | Solovay `∗` (§2.4). The exclusion is conditional on the other arithmetic hypotheses (§3.1) |
| Type-NS | Hilbert | Level(0−) and Level(1) | **+** | Level(0−) `full`, `IQFS` conditional; Level(1) `stated-only` | `Willard2001` Thm 3.4 (p. 13, `full`) for `ISREF(A)` under regular consistency; `Willard2006a` Thm 3 (p. 6, `full`); `Willard2016` Thm 6.7 (p. 24, `full`, conditional on Conj. 6.6) — §5.5, §6.9. At Level(1), `Willard2011`'s `ξ⁻` by Thm 6.6 (p. 22, `full`) from an EA-stability asserted without proof (p. 46, `stated-only`) — §6.10, **D87** |
| Type-Almost-M | Tableaux | Level(0−): no proof of `⊥`, stated as a `Π^R₁` sentence (§3.3) | **−** | `sketch` | `Willard2009` Thm 5 (p. 29, `sketch`) for `Ax-3`; Lem. 5 (p. 24, `sketch`) for `Ax-4` |
| Type-Almost-M | Herbrand | Level(0−) and Level(0^R) | **+** | Level(0−) `full` for `Ax-3`, `sketch` for `Ax-4`; Level(0^R) `stated-only` | `Willard2009` Thm 4 (p. 14, `full`) for `Ax-3`; Lem. 6 (p. 26, `sketch`) for `Ax-4`; at Level(0^R), `Willard2011`'s `ξ^R` by Thm 5.11 (p. 19, `full`) from an E-stability asserted without proof (fn. 33, p. 49, `stated-only`), §6.10 |

For Ax-3 and Ax-4 the sign changes with the apparatus (§7.4, **O100**).
This comparison gives no negative conclusion for every other member of
the same profile. In `Willard2001`, keep the Hilbert construction,
tableaux construction and proposed extension separate (**O98**).

### 8.1 State the boundary once, then coordinatise it

The corpus contains **five** parameterisations of "how much may I have before
the effect bites", and no paper relates any two of them. These are related questions with distinct hypotheses and conclusions (obligations **O49**, **O60**;
drift **D38**).

| Dial | Positive | Negative | Status of the two halves |
| --- | --- | --- | --- |
| **`ℜ`** — TabList intermediate class | `Π*₁ ∪ Σ*₁` | `Π*₂`, `Σ*₂` | `sketch` / `sketch` |
| **Level(n)** — what Group-3 quantifies over | Level(1) | Level(2+) | `full` / `full` (G35) |
| **Hybrid(H)** — naming growth rate | `H = 1` | `H > 1` | `stated-only` / `stated-only` |
| **`Herb−k`** — Herbrand intermediate class | `k = 1` | `k = 2` | `stated-only` / `stated-only` |
| **`Z`** — which LEM instances are logical axioms | `Δ*₀` | `Π*₂` and above | `stated-only`; **`Π*₁` open** |

Two of these must **not** be merged. `Willard2004`'s `ℜ` parameterises which
*intermediate theorems* a TabList proof may use; `Willard2020`'s `Z`
parameterises which *LEM instances* are logical axioms. Theorem 3 of `Willard2004` (PDF pp. 8–9) gives a sketched Level(1)
construction for each consistent extension of PA with intermediates from
`Π*₁ ∪ Σ*₁`. Theorem 2 rules out even Level(0−) for the two second-level
classes under the respective additional PA theorems V_A and V_B and the
U-Grounding setting. In `Willard2020` (PDF p. 19) the claimed positive
case is **Δ*₀**, for both enrichment variants. The **Π*₁ case is conjectural**.
Willard asserts failure at Π*₂ and above. See §9.1, **D34** and **O46**.

Three dials name their transition point rather than bracketing it — note that
this three is a different tally from the five above, and one of its members is
not a row of that table:
`Hybrid(H)` at `H = 1`, `Herb−k` at `k = 1`, and — most finely — `Willard2002c`'s
**two-index `R(i,j)`**, where `R(1,1)` works and **`R(2,1)` fails**. The `ℜ` dial
of `Willard2004` is a *projection* of `R(i,j)` onto one index (drift **D46**),
so the two-index form carries strictly more information and is the sharpest
localisation in the corpus. All three named thresholds are `stated-only` on both
halves. Obligation **O60**.

### 8.2 Reading the matrix honestly

An affirmative entry can rest on a construction, a cited proof or an
asserted extension. For example, the Herbrand variant of the 2001 reflection
scheme has weaker evidence than the tableaux case. Preserve the status of
each result when reading across a row.

A dash means no entry here. It does not express impossibility. The
real-valued line (`Willard2005-TAB`, `Willard2006b`) sits outside the integer
grid entirely, since `IS_D(A′)` recognises multiplication as total over
simulated reals — and the qualifier that must travel with that sentence is
**truncated-mantissa**: `Willard2006b` Theorem 2 admits Definition 4's
*truncated* floating-point `×`, while Theorem 6 (pp. 9–10, `sketch`) supplies a Π⁻₁ sentence W such that no consistent extension containing W can both verify tableaux consistency and include totality of Definition 6’s
untruncated `LongMult`, the operation retaining the full mantissa. Remark 3 gives the reason in one example
(`R₀ = 2.0`, `R_{i+1} = R_i · R_i`): Def. 4 stores `2^{2^n}` in `k + n` bits,
Def. 6 needs `O(k·2^n)`. Keep this distinction even when reading the informal descriptions
(obligation **O90**). The ASL-2005 technical report is unlocated (**G36**).

**Why the stronger method matters.** `Willard2005-TAB` Theorem 6 (p. 12,
`sketch`) adds self-consistency under Tab-1. Its restricted cut applies
to Tier(1). Theorem 7 (p. 13, `stated-only`) supplies the crucial computable
translation of each Tier(1)^⊕ formula with bounded-real quantifiers into a
logically equivalent Tier(1) formula. Thus the restriction allows the
translated real bounds of §1.2. The conference paper defers the translation
proof. Compare `Willard2006b` Theorem 3 and its proof ending on p. 8.
Obligation **O92**.

---

## 9. Frontier and open problems

### 9.1 The `Π*₁` conjecture, and what it actually asks

`Willard2020` §7 conjectures that the `Δ*₀` evasions "will continue at the
`Π*₁` level, but **this fact has not yet been formally proven**". This is the
corpus's sharpest open problem, and drift **D34** sharpens it further.

On `Willard2004`'s `ℜ` dial, the `Π*₁ ∪ Σ*₁` case is **affirmative but only
`sketch`** (Theorem 3, at Level(1); gap **G35** records that its PROBE
construction was deferred to a longer version that has not been located). On `Willard2020`'s `Z` dial, the `Π*₁` case is
**conjectured**. A transfer between the two mechanisms would require a separate
argument controlling the changed proof codes and self-reference. Willard’s
2020 conjecture concerns the enriched systems directly. It asserts no
translation theorem about 2004 proofs.

`Willard2004`'s `W₄` and `W₅` (Eqs. 12–13) make the connection concrete: they
are already Z-enrichment axioms in `Willard2020`'s sense, for the two `Σ*₀`
predicates `Prf` and `Subst`, and Lemma 5's proof uses them exactly to generate
the `∨`-elimination splits its case analysis needs. So the LEM-as-axiom device
that `Willard2020` makes its centrepiece is present in restricted form in the
base theory of the 2004 negative theorem, sixteen years earlier (drift **D39**).

**The earlier bounded case.** `Willard1993-TR` printed p. 35, footnote,
describes adding Φ ∨ ¬Φ for each Δ₀ sentence. Willard argues that Group-2
already supplies the conditional from A-provability of this disjunction
to the disjunction itself, allowing Δ₀ cut simulation with only polynomial
overhead. This explains the earlier construction. It does not establish
the 2020 extensions for the changed language or for base-variable
enrichment, still less for Π*₁. **O56**, G22.

### 9.2 Conjecture 6.6, and why `IQFS` is conditional

`Willard2016` Conjecture 6.6 is **the corpus's one unproved load-bearing
lemma**: Theorem 6.7 — `IQFS`'s consistency preservation, and the whole θ line
— holds only if it does, and Remark 6.8 says so.

Willard writes that "we are **essentially 100 % confident** that Conjecture
6.6 is true" (p. 24), and the appendix argues the case. §A.1 derives the constant:
`θ` is the only growth-permitting primitive in `L^Q`, and the `Π^Q_1`/`Σ^Q_1`
definitions forbid `θ` outside the `E_j` terms, so a proof can reach `n > 2`
only by isolating `d+1` distinct powers of 2; at six bits per symbol this
forces `Log₂(P)` to exceed `Log₂(K)` by a factor of at least 6 — and Willard
notes the `1/6` is "a **conservative overestimate**".

§A.2 explains why it is nonetheless only a conjecture, and the reason is
striking: **the analogue of Conjecture 6.6 is false when Successor replaces
`θ`**, and the Pudlák–Solovay result `++` is proved precisely *by using that
falsity*. The conjecture therefore asserts exactly the failure of the mechanism
that proves the theorem it evades. Three differences are offered — `θ`'s
iterates may be **monotonically decreasing**, `θ` is a Q-Function with `ℵ₁`
solution vectors, and the `Π₁` axioms about `Add`/`Mult` are "fully irrelevant
to `θ`'s behavior".

One further qualification is Willard's own and belongs in any presentation:
`IQFS(β)` "**does not need** an actual formal proof … All it needs, from a
strictly minimalistic perspective, is for the Conjecture 6.6 to hold true
**under the Standard Model** (even if its formal proof is independent from …
Peano Arithmetic and/or ZF Set Theory)."

**Pudlák’s Extender question.** Can an injective F whose range omits zero
support a self-justifying system of Infinite Far Reach? `Willard2006a`
pp. 33–34 adds F with (43)–(44) to Group-1 of `ISCE` and adjusts Group-3
to refer to the enlarged system. Consistency of `IS.Extender(A)` is
conjectural. Theorem 7 (p. 34, sketch) identifies an obstruction if F
is also strictly increasing. There exists a Π⁻₁ theorem W of PA such
that no consistent α proves W, (43)–(45) and its own Hilbert consistency
together. The extra premises matter. **G27**, **O53**.

### 9.3 A smaller open question, and a refuted conjecture

`Willard2002a` §7 poses an explicit problem: **what is the simplest and
shortest `Π₁` sentence `V` such that `Q + V` is a threshold** for the tableaux
effect? Willard notes his own `V` "could be shortened considerably", having
been chosen to shorten the *proofs* rather than the sentence; Comment 3.6
explains the trade-off between the two halves of the argument.

And one conjecture in the corpus is **refuted by Willard's own later work**:
`Willard1993` §6 conjectured that the cut-permitting `IS_+(A)` and `IS*_+(A)`
also satisfy part (ii) of self-verification. (The star in `IS*_+(A)` is a
**system-name** star and has nothing to do with §3.3's formula-class stars,
which mark the multiplication-free classes `Δ*₀`, `Π*ₙ`, `Σ*ₙ`. Drift **D8**
warns of exactly this collision; the two 1993 witnesses also diverge here,
the chapter writing `IS*(A)` where the TR writes `IS^{Σ₁}(A)`. Noted
2026-09-05, finding F20.) They do not — but **no Willard
paper says so**. The refutation is an inference drawn by this codification
(obligation **O8**) from four sources: TR 93-10 Proposition 7, Solovay's
theorem, `Willard2004` and `Willard2005` Theorem 5. It is carried here as a
codifier's synthesis, not as a result Willard published.

### 9.4 The nachlass, and what remains unwitnessed

C12 extracted nine witness-grade records from the nachlass, including the
2025 Tab/Xtab and boundary drafts, the 2008 ZCF/`WZF` set-theory notes, and the
**Hájek correspondence — which is not Willard's own writing but an exchange with
a third party, and must not be read as a Willard source** (drift **D77**;
`../extraction/dew-hajek-correspondence.md` marks the autograph portions). The
phrase here read "from Willard's papers" until 2026-09-05, which D77 exists to
prevent (finding F-C5). They are witness-grade: they record what Willard was
working on, not established results. The 2008 ZCF drafts extend the
**finite-set reading** of SJAS whose origin is `Willard2001` Remark 3.8, not
2008 (obligations **O36**, **O94**). The 2025 drafts carry title-page and
referee witnesses for `Willard2021` (obligation **O95**).

The principal unwitnessed items are recorded as gaps rather than papered over:

| Item | Gap | Status |
| --- | --- | --- |
| `Willard1997`, KGC5 Vienna, LNCS 1289 pp. 319–334 | **G2** | blocked; no open-access copy |
| `Willard2021`, JLC 31(1) pp. 375–392 | **G1** | unacquired; the terminal paper |
| ASL-2005 floating-point technical report | **G36** | confirmed to exist by `Willard2005` [71]; primary witness for the real-valued line |
| `[Wi94]`, "The ETR Reflection Principles…" | **G14** | unlocated; the **only** source of TR 93-10 Proposition 8's proof |
| TABLEAUX 2003 position paper | **G4** | existence unconfirmed |

Two further items are unwitnessed but **accepted** rather than open: the
unabridged `Willard2000-TAB` (**G30**) and `Willard2004`'s longer version
(**G35**), both searched for at C12 and not found in the nachlass.

---

## 10. Provenance apparatus

### 10.1 Conventions

Provenance is inline, and the standard is exact in this form: **every numbered
item cited above — theorem, lemma, definition, remark or conjecture — names its
paper, its numbered item and its page where it is introduced.** That holds in
the block quotes of §§6–7, in the tables of §5.2, §5.5, §5.6, §6.9, §6.10 and §7.4,
and in §8.0's cell table. Two qualifications, both deliberate. A result
restated at the point of *use* (§7.6's status roll-up, §6.7's back-reference)
carries the status and the item but not a second copy of the page; the page is
at the introduction. And where a claim is cited to a section or a bare page
without a numbered item — `Willard2002a` p. 5, `Willard2004` §7, `Willard2020`
§8 — it is because Willard states it there without numbering it, and every such
claim is `stated-only` and marked as such (§4.6).

Page numbers follow the convention of each extraction record. `Willard2016` is
cited by PDF page, which is the printed number plus 1. `Willard2011` is cited by
printed page, which is the PDF page minus 1.

Proof statuses are `registry/results.md`'s and are restated at the
point of *use*, not only at introduction — §6.9, §8.0 and §8.2 exist for that
reason. Divergences between papers are cited to the drift ledger and left
standing; §10.2 states how many such divergences there are, so that a citation
here can be checked against a known total.

### 10.2 The machine-checked layer

| Registry | Contents |
| --- | --- |
| [`registry/corpus.md`](registry/corpus.md) | 45 items ruled by the throughline test; 33 extracted |
| [`registry/systems.md`](registry/systems.md) | 62 rows, 50 distinct canonical labels at C13 |
| [`registry/results.md`](registry/results.md) | 528 numbered items, 24 canonical topics |
| [`registry/notation.md`](registry/notation.md) | 227 notation rows |
| [`registry/coverage.md`](registry/coverage.md) | what was actually read, as page ranges — 33 rows, all `complete` |
| [`registry/gaps.md`](registry/gaps.md) | 42 gaps, including unresolved coverage questions |

And the two concordance registers this document cites by id:

| Register | Contents |
| --- | --- |
| [`concordance/drift-ledger.md`](concordance/drift-ledger.md) | **75 entries under 74 ids.** Ids run **D1–D51, D53–D57, D70–D87**; **D52 and D58–D69 were never issued**, so id continuity may not be assumed. The additional entry is `D1-supplement`, a later corroboration filed against D1 |
| [`concordance/composition-obligations.md`](concordance/composition-obligations.md) | 97 obligations; ids O1–O80 and O90–O106, with O81–O89 never issued (§10.4) |

### 10.2.1 Drift by concept: the index

The ledger's own order is chronological, by the extraction pass that found each
entry, so it cannot be read by subject. This index supplies the subject order,
and it is **exhaustive**: every one of the 74 ids appears below exactly once,
under the concept it primarily concerns. A reader asked to enumerate all known
drift for a concept should read the row, then read those entries in the ledger.

| Concept | Drift entries |
| --- | --- |
| **Bibliographic and witness identity** — which artifact is which, and what the page actually shows | D1 (+ `D1-supplement`), D2, D20, D22, D27, D37, D57, D70, D71, D72, D73, **D77**, D78 |
| **The Solovay communication** and its formulations | D4, D19 |
| **System identity and naming** | D5, **D8**, D18, **D21**, D33, D51, D75, **D76** |
| **Language: grounding functions and signature** | D10, **D11**, **D23**, **D35**, **D53**, **D80**, D83, D84, **D86** |
| **Formula classes** | D9, **D50**, D74 |
| **Deductive apparatus, tableaux rules, and "cut"** | D7, D17, **D30**, **D32**, **D42**, D48, **D54** |
| **Totality, growth, and axiom-versus-theorem** | D12, D15, D16, **D29**, **D82** |
| **The envelope and its constants** | **D3**, **D6**, **D25**, D26, **D41**, D45, **D56** |
| **Consistency notion, reflection, and admission conditions** | **D24**, **D31**, **D55**, **D79**, **D87** |
| **Arithmetization and the diagonal step** — bounded proof predicates and the checking proof | D81, **D85** |
| **Boundary dials, the two branches, and the frontier** | **D34**, **D38**, **D39**, D43, D44, **D46**, **D47**, **D49** |
| **Corpus architecture and the downstream lines** (§10.5) | D13, D14, D28, **D36**, **D40** |

Ids in **bold** have explicit citations in §§1–9 or §10.5. Five
entries bear on a second concept and should be read from both rows: **D29**
(also Type-Almost-M, §3.1), **D32** (also "cut", §4.3), **D42** (also the `Z`
dial, §7.3), **D46** (also system naming, §8.1), and **D85** (also axiom versus
theorem, §7.3).

Worked example, for the concept T5 of the acceptance suite probes. *Semantic
tableaux*: the row above gives D7, D17, D30, D32, D42, D48, D54, and this
document cites four of them at the point of use — **D54** (six rules or eight,
§4.4), **D30** (the Linear-Sum Effect's three names, §4.5), **D42**
(LEM-as-axioms is not Gentzen's cut, §7.3) and **D32** (four definitions of
Definable Cut, §4.3). The remaining three — D7 (when the apparatus became a
definitional parameter), D17 (cut-free object systems reasoned about with cut),
D48 (`Willard2009` Appendix B is not self-contained) — are in the ledger and
are not cited above. That is the complete enumeration, and it is checkable
against the total.

`audit.sh` enforces referential integrity, the type/proof/topic enumerations,
and — since 2026-08-27 — that every `complete` coverage row images the witness
**in full**. It is green as a merge condition.

### 10.3 Two standing hazards

Every formula in this document was read from a **rendered page image**, not
from extracted text. Two reasons, both discovered the hard way.

**H1.** `pdftotext` renders JSL small-caps headings as `D EFINITION`, so naive
greps miss every heading; the sweep recipe must be uncapped and
case-insensitive.

**H2.** `pdftotext` substitutes plausible ASCII for mathematical typography and
**fails silently**. Recorded instances: Fraktur `ℑ` as `=`; a script glyph as
`f`; dropped numeral overbars, tower super/subscripts and floor/ceiling
delimiters; `1/3` collapsed to `31`; `⊙` as `J`; `y′` as `y 0`; `C*_j =
2^{2^{j−2}}` flattened to `2 2 j−2`; two differently decorated `ψ`s collapsed
to one. Worst of all, **`℧` (U+2127) renders as the digit `0`**, so
`Willard2007-APAL` Definition 11 reads "a `Π₁` sentence **0**" — plausible
English, wrong content, and nothing on the page flags it. That glyph is used
four different ways across four papers.

A criterion applied to a corrupted source cannot detect the corruption. This is
why the visual-control rule is unconditional: **every page of every document,
read twice, once as text and once as an image.**

### 10.4 Where the composition obligations stand

The 97 obligations in
[`concordance/composition-obligations.md`](concordance/composition-obligations.md)
are the checklist this document was composed against. Ids run O1–O80 and
O90–O106; O81–O89 were never issued. See the register for the disposition of each item. The [December review](review/2026-12-22.md)
identifies the limits of this check. Open mathematical and source questions
remain in the gaps ledger.

### 10.5 Who reads this document next, and the two re-derivation targets

This statement was not written to stand alone as an end in itself. Its charter
(`ADR-0001-codification-charter.md`) names three consumers, and a reader
checking this document against their work needs to know they exist.

- **The Refinement stage**, which may freely depart from Willard's
  presentation to articulate the objective concept, and which inherits this
  statement, the result matrix, and the drift ledger.
- **The computational-analogue programme** — the NC-SJAS plan, the
  **affine-tree ADR line**, and the Proflog SJAS profile — which mechanises
  rather than restates.
- **The C4 method gate**, which fidelity-checked the `Willard2005` extraction
  against two prior, independently produced partial re-derivations of the same
  material. Those two are the targets below.

**Target 1 — the affine-tree transfer dictionary's Willard column.** The
affine-tree design document (`docs/design/affine-tree-sjas.md` §2–§3, with its
summary in `docs/adr/ADR-0001-affine-tree-sjas.md` under "Decisive Finding")
re-derives the 2005 preservation engine and tabulates a **transfer
dictionary**: a two-column map whose left-hand — *Willard* — column names each
construct of that engine, and whose right-hand column gives the affine-tree
counterpart. The Willard column is re-derivable from this document alone, and
these are its entries with the section that states each:

| Willard-column entry | Anchor | Here |
| --- | --- | --- |
| `Normed(a,b)`, both clauses, including "absolutely no other function symbols" | `Willard2005` Def. 4, p. 19 | §6.3 |
| `θ`-Compactification, parts (A) and (B), with side condition `p ≤ ⌈a/b⌉+1` and `θ < 1/3` | Def. 5 + Eq. (18), p. 19 | §6.3 |
| The engine theorem | Thm 1, p. 19, `full` | §6.4 |
| Its proof recital: minimal pair, `Normed(m−1, 1)`, and the small-code check including the m = 3 endpoint | pp. 19–20; obligation **O1** | §6.4 |
| `App∀(a)` / `App∃(b)`, restricting **unbounded** quantifiers only | Eqs. (16)–(17) | §6.2, §6.3 |
| U-Length, U-Depth, U-Height | p. 22 | §6.5 |
| The valuation bound `Val(u) ≤ b·2^{Δ(s)}`, and "the Double operation is the fastest available growth function" | Eq. (19); Lemma 1 case (c) | §6.5 |
| Lemma 1, Positive Branch, greedy `Probe(a,b,T)`, **nine** subcases | Lemma 1, p. 23, `full` | §6.5 |
| Lemma 2, non-closure, and the delicacy in the *negation* | Lemma 2, p. 25, `full`; obligation **O27** | §6.5 |
| The coding-density window `1/d ≤ θ < 1/3`, `d = 5`, `θ = 1/4` — three constants, not one | Eq. (20); Thm 2, p. 26; Def. 5 | §6.6 |
| Remark 4: multiplication as a ninth function symbol makes Def. 5 impossible, and the inherited apparatus-independence | Remark 4, p. 21 | §6.7 |
| `IS_D(β)` and its aliases | drift **D76** | §5.1, §5.5 |

A re-derivation is *checked*, not merely produced, by comparing it against what
the gate already found. It found three divergences, all in this target, all at
one point — the relation between coding density and `θ`. §6.6 carries the
correction (`θ ≤ 1/5` inverts the relation; drift **D6**, obligation **O3**);
§6.6's three-constants table carries the second (drift **D3**, obligation
**O2**); and §4.6 and §6.8 carry the third, the dropped `stated-only` caveat on
the non-tableau apparatuses (gap **G8**). A re-derivation that reproduces the
inversion has failed the check; one that reproduces §6.6's window has passed.

**Target 2 — the 2026-07-27 apparatus-audit claims.** One artifact, dated two
ways, and both dates are correct: the survey is
[apparatus survey](review/2026-07-27-willard-deductive-apparatus-survey.md), written
2026-07-27 and committed as Proflog `a7af9f7` on 2026-07-28. It asked which
mechanisms besides tableaux, Hilbert and Herbrand can serve as the `D` of a
self-justifying system. It made five claims, each of which this document
carries:

1. **A deductive apparatus is its logical axioms *together with* its inference
   rules**, so adding LEM as logical axioms yields a *different* apparatus even
   when the terminal rule is unchanged — §2.1, §4.1, and §7.3's `Xtab`.
2. **Resolution is an affirmative candidate**, on two independent statements:
   `Willard2011`'s `ξ^R` (a Herbrand-style or Skolemizing method) and
   `Willard2020` §8's `Res`/`Xres` split — §4.6, §8.0's Type-Almost-M rows.
3. **Cut-free sequent calculus is an affirmative candidate for the Type-A
   line**, while Gentzen-with-cut is Hilbert-like and is excluded for that line
   by Solovay's theorem — §2.4, §4.6, §6.8.
4. **None of these generalizations is printed.** No complete resolution- or
   sequent-specific compactification proof exists in the accessible corpus —
   §4.6 ("claimed five times, proved never"), §6.8's Remark 1, gap **G8**.
5. **Several neighbouring devices are not values of `D` at all** —
   Kreisel–Takeuti cut-free analysis, definable-cut localization, passive
   induction, Gentzen transfinite induction, the Dialectica interpretation and
   Artemov's infinite-schema approach change the logic, the domain, or the
   shape of the consistency target instead — §1.3 (Artemov), §4.3 (definable
   cuts), §4.5 (passive induction, a device *within* tableaux, not an
   apparatus).

A reader who derives a different list from §4 has found either an error here or
a change in the survey, and either is worth reporting: catching exactly that
divergence is what the gate is for.
