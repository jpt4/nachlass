# Result Matrix (C13)

The grid projects language profiles and deduction methods. A positive
entry identifies a construction or a proposed extension. A negative
entry records an exclusion under its own hypotheses. A question mark
indicates an open case. For levels, hypotheses and proof status by
result see [§8.0 of the statement](../codified-sjas.md).

For the 2011 theorems that unify four of these paradigms see
[§6.10](../codified-sjas.md#610-the-2011-unification-one-engine-for-every-configuration).
They are `full`, but each needs a stability premise that is proved only for `ξ*`.

Statuses are `full`, `sketch`, `cited` and `stated-only`. Each applies to
the particular result beside it. A cell can contain more than one result.

---

## 1. The main grid

| Profile ↓ / Apparatus → | Hilbert-Frege | Semantic tableaux | TabList / Tab-1 | Herbrand | Xtab |
| --- | --- | --- | --- | --- | --- |
| **Type-M** (×, +, S total) | **−** Pudlák 1985 / Solovay `∗` | **−** `Willard2002a` Thm 6.4 · *sketch*; `Willard2007-APAL` Thm 6 · *full* | — | **−** Adamowicz–Zbierski, Salehi — **not a Willard result**; see §3 | — |
| **Type-A** (+, S total) | **−** by Solovay `∗` a fortiori | **+** Level(0−) · `Willard2001` Thm 4.3 · *full* under regular consistency, and Level(1) · `Willard2005` Thm 3 · *full* | **+** Level(1) · `Willard2005` Thm 5 · *full*; `Willard2004` Thm 3 · *sketch* | **+** λ-reflection extension · `Willard2001` Rem. 5.6 · *stated-only* and Level(1) · `Willard2005` Rem. 1 · *stated-only* | **−** `Willard2020` Thm 4.5 · *sketch* |
| **Type-Almost-M** *(off-lattice — see below)* | — | **−** `Ax-3` · `Willard2009` Thm 5 · *sketch* | — | **+** Level(0−) `Ax-3` · `Willard2009` Thm 4 · *full*; **+** Level(0^R) · `Willard2011` `ξ^R` · stability *stated-only* (fn. 33, p. 49) | — |
| **Type-S** (S total only) | **−** Solovay `∗` · *cited, never published* | *not studied* | — | — | — |
| **Type-NS** (no successor totality) | **+** Level(0−) — see §2 for the naming-convention split; **+** Level(1) · `Willard2011` `ξ⁻` · stability *stated-only* (p. 46) | — | — | — | — |

**Type-A with Xtab.** The negative entry records Willard's assertion.
Failure of consistency preservation needs a single sound input with
an inconsistent image. For the scope of the additional automatic
inconsistency clause see [§7.3](../codified-sjas.md#73-the-negative-controls)
and the [independent comparison](../../refinement/local-totality/fixed-basis.txt)
of two inputs using the same Group 1 (O105, G42).

**Type-Almost-M is not a point on the totality lattice.** `Willard2011`
defines it as proving addition- and multiplication-totality **as theorems while
treating none of the totality sentences as axioms**, with genuine `+` and `·`
function symbols — so it is the axiom-versus-theorem distinction, not a
totality-strength one (drift **D29**). `ξ^R` is such a system by Willard's own
statement (Appendix D), and so is `Ax-3`; both belong in this row rather than
in Type-A. The explicit tableaux exclusion in the grid concerns
`Ax-3`. Transferring it to a different axiom presentation requires a separate
argument.

**Additional asserted methods.** `Willard2005` Remark 1 (p. 20) also
names the cut-free sequent calculus, `Tab-Q*₁-List` and Hilbert deduction
with intermediates restricted to Q*₁. Each extension is `stated-only`.
The restricted Hilbert variant falls outside the ordinary Hilbert column.

Every Hilbert exclusion by Solovay assumes the other hypotheses of
`Willard2006a` Theorem 2, including the arithmetic laws. A dash denotes no
entry. For the difference between self-consistency and reflection as an
axiom scheme, see the codified statement §§4.3 and 5.2.

---

## 2. Inside Type-NS × Hilbert: the naming convention is the variable

The system barely changes across this row (see [`genealogy.md`](genealogy.md)
§4). What changes is how the constants `C_i` are named — which is to say, how
fast the system's integers grow.

| Naming convention | `C_i` | Verdict | Source | Status |
| --- | --- | --- | --- | --- |
| **incremental** | `C_{i−1} + 1` | **+**, but *not* Continuously Expanding | `Willard2001` Thm 3.4 (`ISREF`) | *full* |
| **additive** | `C_{i−1} + C_{i−1}` | **+** and Continuously Expanding | `Willard2006a` Thm 3 (`ISCE`) · *full*; `Willard2011` App. D-3 (`ξ⁻`) · stability *stated-only* | |
| **Hybrid(H)** | `⌈2^{[Log i]^H}⌉·C_{i−1}` | **+** at `H = 1`; **−** for `H > 1` | `Willard2006a` p. 30 | *stated-only* |
| **multiplicative** | `C_{i−1}·C_{i−1}` | **−** for systems that prove all PA's `Π⁻₁` theorems and have Concise Encoding (Thm 4), or that contain one fixed `Π⁻₁` theorem `W` of PA (Thm 4\*) | `Willard2006a` Thm 4 · *full*; Thm 4\* · *sketch* | |
| **θ Up-Walking** | three constants only | **+** *conditionally* | `Willard2016` Thm 6.7 · *full* — **conditional on Conjecture 6.6**, which is *stated-only* | |

**Three dials name their transition point** rather than bracketing it:
Hybrid(H) at `H = 1`, `Herb−k` at `k = 1`, and — most finely —
`Willard2002c`'s two-index **`R(i,j)`**, where `R(1,1)` works and `R(2,1)`
fails, of which `Willard2004`'s `ℜ` is a one-index projection (drift **D46**).
All three are `stated-only` on both halves.

**`Willard2006a` pp. 7–8 says why the ordering is what it is**: the incremental
convention "grows too slowly" to be Continuously Expanding; the multiplicative
one is too fast to be self-justifying; the additive one is "simultaneously
*sufficiently slow* to satisfy Theorem 3's self-justification property while
also *sufficiently fast* to satisfy the continuous expansion property."

---

## 3. The axiomatization row: `Ax-3` breaks the grid

`Willard2009` is the one place where the *theory* is held fixed and only the
**axiomatization** varies. `Ax-1`, `Ax-2` and `Ax-3` prove **the same
theorems** (Theorem 1), and yet:

| System | Herbrand | Semantic tableaux |
| --- | --- | --- |
| `Ax-1`, `Ax-2` (= `T-1`, `T-2`) | **−** threshold · **not a Willard result**: `Willard2009` p. 18 credits Adamowicz–Zbierski [1,3] and Salehi [33] | **−** threshold · `Willard2007-APAL` Thm 6 · *full* |
| **`Ax-3`** | **+ anti-threshold** · `Willard2009` Thm 4 · *full* | **−** threshold · `Willard2009` Thm 5 · *sketch* |
| `Ax-4` | **+ anti-threshold** · Lem. 6 · *sketch* | **−** threshold · Lem. 5 · *sketch* |

This is the corpus's sharpest single fact: **one theory, three axiomatizations,
opposite incompleteness properties** — because the systems cannot prove that
they are equivalent. `Willard2006-WoLLIC` p. 10 states the consequence most
sharply, and the journal version drops it: `Diag(1)` and `Diag(2)` are
**provably logically invalid**, `Diag(3)` is valid (drift **D47**, obligation
**O69**).

**Theorem 5 is the counterweight** that stops Theorem 4 being read as a general
evasion (obligation **O64**) — and it is `sketch`, resting on
`Willard2007-APAL`'s eight elimination rules (gap **G32**, now closed by that
paper's extraction).

---

## 4. The level dimension (Axis 3) as a boundary

Fix Type-A and tableaux; vary what the Group-3 axiom quantifies over.

| Level | Verdict | Source | Status |
| --- | --- | --- | --- |
| Level(0−) | **+** | `Willard2001` `IS(A)`, `SJAS-Origin` | *full* |
| **Level(1)** | **+** | `Willard2002c` `IS-1(A)`, if `A` with the Group-1 schema is consistent; `Willard2005` Thm 3; `Willard2011` `ξ*` (Thms 6.6, D.4) | *full* |
| Level(2) / **Level(2+)** | **−** | `Willard2004` Thm 1 | *full*, modulo gap **G35** |
| `Π*₂`, `Σ*₂` as TabList intermediates | **−** | `Willard2004` Thm 2 | *sketch* |

`Willard2004` §1 calls the gap between Level(1) and Level(2+) "**very narrow**".
It is the only boundary in the corpus whose negative half is *proved* rather
than sketched or asserted — and even that proof defers its `T* ≤ N²` step to a
"longer version of this paper" that has not been located (**G35**).

---

## 5. The restricted-cut dial

Five parameterisations of "how much cut may I have", none related to the others
by any paper (drift **D38**).

| Dial | Positive | Negative | Status of both halves |
| --- | --- | --- | --- |
| **ℜ** (`Tab-ℜ-List` intermediates) | `Π*₁ ∪ Σ*₁` — `Willard2004` Thm 3 | `Π*₂`, `Σ*₂` — Thm 2 | *sketch* / *sketch* |
| **Level(n)** | Level(1) | Level(2+) | *full* / *full* (G35) |
| **Hybrid(H)** | `H = 1` | `H > 1` | *stated-only* / *stated-only* |
| **`Herb−k`** | `k = 1` (Item II) | `k = 2` (Item I) | *stated-only* / *stated-only* |
| **`Z`** (LEM instances as logical axioms) | `Δ*₀` | `Π*₂` and above | *stated-only*; **`Π*₁` open** |

**The Π*₁ case for Z remains conjectural in the source.** `Willard2020`
PDF p. 19 asserts the two endpoints without a detailed proof. The 2004
positive result for TabList intermediates is sketched (G35). It does not
establish a transfer between the proof systems (D34).

---

## 6. What the matrix is missing, and why

| Cell | Why empty |
| --- | --- |
| Type-A × cut-free sequent calculus | extension stated without a general proof — obligation **O80** |
| Type-A × resolution | same; `Willard2002a` p. 5 (2002) and `Willard2020` §8 |
| Type-NS × cut-free apparatuses | not studied; the Hilbert line exists *because* cut is retained |
| Real-valued / floating-point | `Willard2005-TAB`, `Willard2006b` sit outside the integer grid: `IS_D(A′)` recognises multiplication as total **over simulated reals with truncated mantissas**. See `Willard2006b` Thm 6 for the obstruction with LongMult and the extra premise W. Its primary witness, the ASL-2005 technical report, is unlocated — gap **G36** |
| `Willard1997` | no witness — gap **G2** |

---

## 7. Reading the matrix honestly

The three proposed transitions in §2 rest on `stated-only` claims. In §3
the two results for Ax-3 differ both in direction and in proof status.
Readers comparing the boundaries should preserve both distinctions.

Four qualifications appear in the composition register under
obligations **O24** (self-justification gives "essentially a 1-line proof"),
**O65** (the arithmetics are "weaker than traditional arithmetics", and G2's
refutation of Hilbert's original programme is "undeniable"), **O72** (the
Q-1/Q-2 split), and **O79** (statement `###`, "is it not *almost cheating*").
