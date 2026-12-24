Does Willard's smaller cut supply the missing witnesses?
Independent reconstruction for D32, D82, O102–O105 and G42
23–24 December 2026 UTC

Result

Yes for the 2001 basis. With the usual representation of successor,
the formulas (79)–(81) give an explicit cut J₂. In it one can prove
existence of the level-one LFCS output, and that it belongs to J₂.
This uses only successor totality and a finite list of universal
bounded-matrix consequences of Peano arithmetic (PA). It also gives
both versions of local Ω₁ discussed on p. 45, with the indexing and
small-input conventions made explicit below. Section 6a extends
the proof to J₃ and each fixed repetition of the length operation.

Yes in the earlier countermodel. There J₂ consists of exactly the
standard integers. The input that had no output is outside J₂.

There is also a second proof. With addition, elementary product
laws and the binary rules for L, one can first shrink the starting
region and then apply the quotient tests. This supplies genuine
outputs at every fixed level. Skipping the first shrink can fail
even with the usual product estimates and the right jump locations.
The missing condition in that example is realization of all smaller
logarithmic heights.

LFCS regularity by itself is insufficient for the strengthened theorem
with the concrete bounded graph below. There is a regular basis over
which no formula can be proved to work. The obstruction persists for
a finite choice of Group 1 and even when the quotient test for J₂ holds
everywhere in a model. The same finite basis can prove the positive
result for another graph of the very same standard function.

The choice of graph matters even more if it is left entirely open.
One bounded formula per level can meet (10), (11) and local totality
in every such basis. One version can stop at a last verified value.
A refinement gives a successor-closed cut as well. It can still
leave too little room for checking proof codes.
The literal Theorem 3 needs only a conditional and remains true.

The Xtab application raises a separate question. I find a counterexample
to automatic inconsistency on the reading that allows any qualifying
finite Group 1 and any bounded proof test correct on actual proofs.
It uses one fixed Group 1 and six-bit trees. The same mapping fails to
preserve consistency at a stronger sound input. These are independent
arguments. Their scope depends on what the specification allows.

Reading guide

  This file §§2–6      The original model, the smaller cut, and what
                       the 2001 arithmetic proves.
  elementary.txt       How to obtain exact heights from binary rules.
  omitted-heights.txt  Why that proof may have to start farther down.
  basis.txt            What fails with the fixed graph G and a weaker
                       basis, including a finite Group 1.
  representations.txt  What can be recovered by changing the formula,
                       and where strict growth can fail.
  proof-codes.txt      What more is needed to reason about proofs of
                       provability, with a positive Xtab derivation.
  four-groups.txt      A short model argument with an extra reference
                       to the proof checker in Group 1.
  fixed-basis.txt      A second construction with Group 1 fixed
                       independently, and two choices of β.
  compact.txt          How the six-bit proof and syntax tests work.

The first five readings answer the local totality question. The
remaining four examine its proposed use in the inconsistency proof.

1. What has to be proved

Willard2020-LFCS, printed pp. 282–284, (9)–(12), Definition 4 and
Theorem 3 (stated-only). For each fixed j at least 1, the predicate P
must hold at 0, 1 and 2, be downward closed, and satisfy

  P(x) and ψⱼ(x,y)  imply  P(y).                              (11)

The equality x = x meets those demands, even for an empty relation.
The stronger question is whether the theory proves

  for every x in P there is y in P such that ψⱼ(x,y).          (T)

Given (11), the new content is existence. Given uniqueness, (T)
already implies (11). A formula defining a cut can have unbounded
quantifiers. The graph and the matrices of the arithmetic laws below
must be bounded. No requirement makes the cut proper in every model.

Fix the 2005 floor convention L(x) = floor(log₂ x) for x ≥ 2, with
L(0) = L(1) = 0. LFCS p. 274 lists Logarithm without specifying the
rounding there. Use truncated subtraction, numerator-returning division
by zero, and the multiplication relation M of (9). For nonzero x,u
this tests y ÷ x = u and (y − 1) ÷ x < u. If either factor vanishes
it tests y = 0. Write 2 for 1 + 1. Set

  Pow(y)       iff  y = 1 or (2 ≤ y and L(y − 1) < L(y))
  G₀(x,y)      iff  M(x,x,y)
  Gⱼ₊₁(x,y)    iff  Pow(y) and Gⱼ(2 L(x+1), L(y)).

Here 2t means doubling. Recursion builds a finite formula for each
fixed j. On ordinary integers Pow selects the powers of two, so Gⱼ
represents exactly

  g₀(x) = x²
  gⱼ₊₁(x) = 2 raised to gⱼ(2 L(x+1)).

In particular g₁(x) = 2^(4 L(x+1)²). G is my choice. Equation (10)
requires standard correctness and leaves the particular formula open.
Whenever a different graph is used below, it is identified.

2. The cut in the original countermodel

Take an elementary extension N of standard arithmetic with its intended
operations. Fix an infinite a. In N take the initial segment

  I = {x | x < 2^(n a) for some positive standard n}.

All operations of L* restrict to I. Even a product of elements with
bounds n and m has bound n+m. Bounded formulas with parameters in I
have the same truth value in I and N. This follows by induction on
formulas because term values stay in I and every bounded quantifier
has the same range. Hence I satisfies every true universal sentence
with bounded matrix. This does not transfer arbitrary cut formulas.

For x = 2^a − 1, the only possible g₁ output is 2^(4a²). It exceeds
every bound of I. Thus the whole domain satisfies (11) with P always
true, but fails (T). This part works for any bounded graph correct on
standard numbers, by elementarity in N and bounded absoluteness in I.

Now evaluate (79)–(81) inside I. Write ℓ(0) = 0 and ℓ(t) = L(t)+1 for
t > 0. This is ceil(log₂(t+1)), the 2001 bit length. In a language with
only L, eliminate the two cases by a bounded definition. Write

  J₀(x) iff for every u there is z with x = z − u.
  J₁(x) iff J₀(x) and for each u in J₀ there is z in J₀
            with x = z ÷ u.
  J₂(x) iff J₁(x) and for each u in J₁ there is z in J₁
            with ℓ(x) = ℓ(z) ÷ ℓ(u).

These have the same truth conditions as the printed quantifiers.
In (80)–(81), when the antecedent about u is false, 2 can serve as
the otherwise unused existential witness.

J₀ = I by addition. J₁ = I by multiplication, taking z = x when u = 0.
For standard x and positive u in I, put r = ℓ(x), s = ℓ(u). If r = 0
take z = 0. Otherwise take z = 2^(rs−1) in N. Its bit length is rs.
Since u < 2^(na) gives s ≤ na, and r is standard, z belongs to I.
For u = 0 take z = x. Thus every standard x belongs to J₂.

Conversely, if x in I is nonstandard then ℓ(x) exceeds each standard
integer. Take u = 2^a in I. A witness z would need

  ℓ(z) ≥ ℓ(x) (a+1).

Every z in I has ℓ(z) ≤ na for some standard n. This is impossible.
Thus J₂ defines precisely the standard part of I. The formula is
evaluated with its unbounded quantifiers ranging over I. It does not
define the standard part in N. In I every standard input has its
standard output in J₂ for each fixed level. Each subsequent quotient
cut in §6a remains the standard part there. The preceding cut already
contains only standard numbers, and all the required quotient witnesses
for those numbers can be taken standard.

3. How the weak theory produces witnesses

Here is a proof for arbitrary models. It does not select the standard
part or assume that a value of g already exists. The following
notation abbreviates bounded formulas.

  H₀(x) = max(2,x)
  Hᵢ₊₁(x) = max(2,L(Hᵢ(x)))
  Bᵢ(x,u,z) iff Hᵢ(x) Hᵢ(u) ≤ Hᵢ(z)
  Sᵢ(x,t)   iff Hᵢ(t) = Hᵢ(x)².

In B expand the product as “there is q ≤ Hᵢ(z) with
M(Hᵢ(x), Hᵢ(u), q)”. In S use M(Hᵢ(x), Hᵢ(x), Hᵢ(t)) directly.
No product term or unbounded search occurs in either relation.

Given a downward closed P containing 2, form a smaller set

  Thin(P,B)(x) iff P(x) and for every u in P there is z in P
                   with B(x,u,z).

Use these arithmetic laws at level i, suppressing the index.

  Weakening    y ≤ x and B(x,u,z) imply B(y,u,z).
  Trimming     B(x,x,w) implies there is t ≤ w with S(x,t).
  Composition  S(x,t), B(x,u,v), B(x,v,w) imply B(t,u,w).

Assume also that for each u in P there is z in P with B(2,u,z).
Then Q = Thin(P,B) contains 2 and is downward closed by weakening.

The crucial step is proving (T) for S on Q. Take x in Q. Use x's
own defining condition at u = x. This gives w in P with B(x,x,w).
Trim it to t ≤ w with S(x,t). Downward closure puts t in P. To see
that t is in Q, take arbitrary u in P. Apply x's condition first to
u, getting v in P, then to v, getting w' in P. Composition now yields
B(t,u,w'). This proves t in Q. No assumption of global squaring, or
of global existence of a number of a given logarithmic height, was
used inside the weak theory.

With addition, start from P equal to the whole domain. The term
Double(max(2,u)) supplies the initial B₀(2,u,z). Put C₀ = Thin(P,B₀)
and Cᵢ₊₁ = Thin(Cᵢ,Bᵢ₊₁). Two Sᵢ steps inside Cᵢ establish the next
starting condition by the universal law

  Sᵢ(x,v) and Sᵢ(v,w) imply Bᵢ₊₁(2,x,w).

Thus every Cᵢ is downward closed, contains 2 and satisfies (T) for Sᵢ.
All iteration here is external, over a fixed finite list of formulas.

To pass from Sⱼ to Gⱼ use the following bounded extraction law.

  For every x = x₀, x₁, …, xₙ = w, if each Sⱼ(xᵢ,xᵢ₊₁) holds,
  there is y ≤ w with Gⱼ(x,y), where n = 2j+2.                 (E)

At level one obtain four successive witnesses inside C₁ by the step
just proved. Apply (E) and use downward closure once. This yields
(T). Uniqueness gives (11). Neither (E) nor uniqueness asserts that
any of these chains exists. The proof of existence of chains is what
the cut construction contributes.

4. Why these are legitimate bounded arithmetic premises

The object theory needs the universal closures of the displayed laws,
including uniqueness for G. The order laws for ≤, the position of 0
and 1 below 2, and the usual facts about max and doubling are understood.
A chain in an antecedent can be universally quantified one link at a
time. Every remaining existential quantifier in these laws has a term
bound. For each fixed j this is a finite list of Π*₁ sentences.

Here is the justification of their truth, made in ordinary arithmetic.
Hᵢ is monotone and takes every integer value ≥ 2. To realize r at
level i+1, realize 2^r at level i. In trimming, the desired height is
at most Hᵢ(w). If a realizing integer is above w, monotonicity forces
w itself to realize the height. Composition is associativity and
monotonicity of multiplication. The change of level uses, for t ≥ 2,

  2^max(2,L(t)) ≤ t², hence 2 max(2,L(t)) ≤ max(2,L(t⁴)).

Let sₙ(t) mean n successive squarings, starting with s₀(t) = t.
For all standard x,

  Hⱼ(gⱼ(x)) ≤ s₂ⱼ₊₁(Hⱼ(x)).

The base case is immediate. For the step use Hᵢ₊₁(2^q) = Hᵢ(q),
Hᵢ(2t) ≤ 2 Hᵢ(t), L(x+1) ≤ 2 H₁(x) and Hᵢ(H₁(x)) = Hᵢ₊₁(x).
The new input height is at most four times the old height, hence
at most its fourth power. This costs two more squarings. One final
squaring makes Hⱼ(w) strictly larger than Hⱼ(gⱼ(x)). Monotonicity now
forces gⱼ(x) ≤ w even on the flat portions of the logarithm. This
proves (E). In particular the last step does not assume that Hⱼ is
strictly increasing.

All these checks use elementary integer identities, induction and
total exponentiation available in PA. For fixed indices the recursive
definitions unroll. The proofs in PA can use those stronger tools
before taking the bounded-matrix conclusions back to the weak theory.
The distinction matters. Merely knowing a universal law is true on
ordinary numbers does not give a proof of it in every weak basis.

5. Comparison with the actual 2001 formulas

Willard2001 pp. 5, 9, 45–47. Successor-Regular includes successor
totality and the Π⁻₁ theorems of PA, as well as conditions concerning
consistency and proof coding. Only the arithmetic hypotheses are needed
here. Use z − u = 1 for successor. An equivalent representation needs
its equivalence proved. Pred(ℓ(x)) implements L(x) in this language.

First start from P = J₀ even without total addition. Two successor
steps show J₀(2). If x = z − u and y ≤ x, there is w ≤ z with y = w − u,
so J₀ is downward closed. Given u in J₀, let t = max(2,u), also in J₀.
Use J₀(t) at t to get w with t = w − t. Because t ≥ 2 this means w
is twice t, and supplies B₀(2,u,w). For any p use J₀(t) twice more,

  t = v − p,   t = r − v.

Together with t = w − t these imply w = r − p. Hence w is in J₀.
All the implications used here have universal bounded-matrix versions
in subtraction. This deals explicitly with truncated subtraction at
zero. With addition, (x+u) − u = x makes J₀ the whole domain.

Next compare the two exact quotient tests with B₀ and B₁. For i = 0
take V(x) = x. For i = 1 take V(x) = ℓ(x). Let

  E(x,u,z) iff V(x) = V(z) ÷ V(u).

In each case Hᵢ(x) ≤ V(x) for x ≥ 2, V(x) ≤ 2 Hᵢ(x) for all x, and
every value ≤ V(w) occurs at some argument ≤ w. For positive length r
one may use 2^(r−1) to verify this last bounded fact externally.

For a preceding cut P as in section 3 with Q = Thin(P,Bᵢ), we have
Thin(P,E) = Q. The two bounded comparisons needed are as follows.

  From the exact test to B, x ≤ 2 is immediate by downward closure of
  Q. Otherwise test at u' = max(2,u). From E(x,u',z) we get
  Hᵢ(x) Hᵢ(u) ≤ V(z) ≤ 2 Hᵢ(z). One application of Bᵢ(2,z,w)
  inside P gives Bᵢ(x,u,w).

  Conversely, from Bᵢ(x,u,z) apply the condition for 2 twice in P,
  getting Bᵢ(2,z,v) and Bᵢ(2,v,w). Then w ≥ 2 and
  V(w) ≥ 4 Hᵢ(x) Hᵢ(u) ≥ V(x) max(1,V(u)). Trim to t ≤ w with
  V(t) equal to that last product. Now E(x,u,t), also for V(u) = 0
  because division by zero returns the numerator.

The forward comparison is a universal implication. The reverse one
concludes “there is t ≤ w with E(x,u,t)”. They require no total product.
Applying them at the two stages identifies J₁ with C₀ and J₂ with C₁
when the starting region is J₀. These are provable equivalences under
the given laws. The later Cᵢ agree with the repeated-length pattern
of (82), as checked in §6a. Other definitions of later cuts may differ.

In the older language replace G₁ by the following bounded formula.

  Pow(y) and there are v,d ≤ y with v − x = 1,
  Add(L(v),L(v),d) and M(d,d,L(y)).

Add(a,b,c) means (b = 0 and c = a) or (b ≠ 0 and c − a = b).
The bounds work because x+1 ≤ g₁(x) even at 0 and 1, and
d ≤ d² < 2^(d²). The old graph therefore has its own version of (E)
and uniqueness in Π⁻₁. There is no appeal to a total addition symbol.

Finally gⱼ(t) ≥ t². With t = max(2,x,u) and Gⱼ(t,w), there is room
below w for the successor of x, the sum of x,u and their product.
Use the universal implication to the bounded versions of these facts.
If x,u belong to the cut, so does t. Obtain w inside the cut and
descend to the three results. Iterating successor externally proves
membership of every fixed numeral. This checks the additional
requirements of the 2001 definition on p. 5.

6. The hierarchy names on p. 45

For Hájek–Pudlák, Ω₁ asks for the second function after the initial
h₀(x) = 2x. Page 45 prints i > 0 for the recursion defining hᵢ₊₁.
That leaves h₁ unspecified. I include i = 0 in this step, with
hᵢ₊₁(0) = 0 and hᵢ₊₁(x) = 2^hᵢ(L(x)) for positive x. Then
h₁(t) ≤ t² and h₂(x) ≤ g₁(x). Its bounded graph uses Pow and L
recursively with Add at the bottom. This indexing repair is needed
only for this comparison.

For Wilkie–Paris the first function is f(x) = x^L(x) for x > 0.
Take f(0) = 1. For d = L(x) > 0, y = x^d just when the 2001 floor
root of y of degree d reaches x and that of y − 1 does not. For
d = 0 use y = 1. This bounded formula uses the 2001 floor Root.
The later ceiling Root convention would require a different test.

For x ≥ 2 put m = L(x). Then f(x) < 2^(m(m+1)) ≤ g₁(x).
The bound also holds weakly at 0 and 1. Each comparison gives a
universal bounded-matrix law “G₁(x,w) implies there is y ≤ w in
the smaller graph”. Consequently J₂ supports both readings of
local Ω₁. This proves the arithmetic step used at (85) for i = 2.
The argument uses no x^x lower bound.

6a. Higher cuts, including (82) and the other indices in (85)

The fourth displayed formula on Willard2001 p. 46 uses the quotient
of iterated bit lengths. Let V₀(x) = x and Vᵢ₊₁(x) = ℓ(Vᵢ(x)).
Starting at J₀, obtain Jᵢ₊₁ by the exact quotient test of §5 with
V = Vᵢ on Jᵢ. This gives (80)–(82) literally, including J₃.
For later indices it is the repeated-length continuation of those
displays. Each claim below concerns a fixed index.

The same comparisons work at every step. For x ≥ 2, Hᵢ(x) ≤ Vᵢ(x)
persists under one more length operation because Hᵢ(x) ≥ 2. The
upper bound Vᵢ(x) ≤ 2 Hᵢ(x) persists for all x since, for t ≥ 2,

  ℓ(2t) = L(t)+2 ≤ 2 max(2,L(t)).

Every value up to Vᵢ(w) occurs at an input ≤ w. For the induction
step first realize the desired length below Vᵢ(w), then realize
that input below w. Thus §5 identifies Jᵢ₊₁ with Cᵢ. For J₀ itself,
the initial construction gives a double of max(2,x) in J₀. A
bounded extraction and downward closure give the double of x.

In the older language use the bounded graph M(x,x,y) at level 0.
In the formula of §5 for level one, replace M(d,d,L(y)) at each
further step by the preceding graph at d,L(y). The bounds still
work. For j ≥ 1, x+1 ≤ gⱼ(x), and d ≤ gⱼ₋₁(d) = L(y) ≤ y.
So (E) transfers to this language at every fixed level. Jᵢ₊₁
has the witnesses for gᵢ, with closure under successor, addition
and multiplication and membership of every fixed numeral.

Both 2001 hierarchies fit. Write h as in §6 and f₀(x) = x,
fᵢ₊₁(x) = x^fᵢ(L(x)). At zero use L(0) = 0 and 0^0 = 1, so
the f values there alternate. Use the fixed small values at 0
and 1. For x ≥ 2 obtain the exponent d by the preceding bounded
graph with d ≤ y, since d ≤ 2^d ≤ x^d. Test the power by the
floor-root comparison of §6, including the case d = 0.

  hᵢ₊₁(x) ≤ gᵢ(x)      and      fᵢ(x) ≤ gᵢ(x).

For h start at h₁(x) ≤ x² and use monotonicity of gᵢ at the two
inner arguments L(x) and 2 L(x+1). For f, the useful stronger
bound for x ≥ 1 and i ≥ 1 is

  2(x+1) fᵢ(x) ≤ gᵢ(x).

For i = 1 check x = 1,2,3 directly. With m = L(x) ≥ 2 the left
side is at most 2 raised to 1+(m+1)², and 1+(m+1)² ≤ 4m².
For the next step treat x = 1 directly. For x ≥ 2 let d = fᵢ(m)
and u = 2 L(x+1). Here m ≥ 1, d ≥ 1, u ≥ 2m, and fᵢ is
nondecreasing at positive inputs by induction. Thus

  1+(m+1)(d+1) ≤ 2(u+1)d ≤ 2(u+1) fᵢ(u) ≤ gᵢ(u).

The first expression bounds the binary exponent needed for
2(x+1)x^d. This proves the stronger bound. For the original weak
bound at zero use fᵢ(0) ≤ 1 ≤ gᵢ(0) for i ≥ 1. Level zero is
x ≤ x². Each comparison therefore gives bounded extraction of the
appropriate Ωᵢ output on Jᵢ₊₁.

Finally g₁ dominates g₀, and the recurrence propagates this
non-strict inequality between adjacent levels. Hence gᵢ dominates
g₁ for i ≥ 1. Apply §6 inside Jᵢ₊₁ to obtain local Ω₁ in both
conventions. This verifies the arithmetic in (85) at all the
indicated indices for this continuation. The statement about
derivability conditions in footnote 20 is a further step.

7. Why the LFCS hypotheses matter

See elementary.txt for an alternative to extraction from a chain.
It proves a local range property by one successor step. At each stage
it forms the set of realized positive-input logarithm values, works
inside that set, then lifts the exponent to the required jump.
See omitted-heights.txt for an example distinguishing this new cut
from the unrestricted J₂ even with the binary logarithm rules.

See basis.txt for the separating theory, the single missing logarithm
value, the finite Group-1 version and the comparison of two graphs.
See representations.txt for the case of a freely chosen graph.
On standard numbers the modified graph has the same values. In a
weak model it can behave like a function with a maximum value.

For restricted provability see proof-codes.txt. Its derivability
conditions require actual bounds on transformations of proof codes.
For a test of the unrestricted reading of Group 1 and the syntax
conditions see fixed-basis.txt. There the primitive length test and
the test using Count agree on all ordinary finite proofs. The theory
cannot prove that agreement uniformly. A designated historical
checker with stronger internal requirements would need a separate
argument. The source statuses remain unchanged. In Willard2001,
Theorem A.1 is stated-only and Theorem A.2 is a sketch. Willard2020
Theorem 4.5 remains a sketch.

Reproduction

Run bash refinement/local-totality/check.sh from the repository root
with Lean 4.16.0 on PATH. No external packages are needed. The script
builds in a temporary directory. Audit.lean rejects local axioms and
theorem dependencies outside propext, Classical.choice and Quot.sound,
and reports the dependencies of the main theorems.

  Thinning.lean        arbitrary-domain proof, standard arithmetic,
                       the explicit graph and the bound for every j
  Quotients.lean       formulas (79)–(81), successor start, comparison
  InitialSegment.lean  finite inequalities transferred to the earlier
                       countermodel, and the calculation at 63
  OldLanguage.lean     bounded graph in the older language, arithmetic
                       and membership of fixed numerals
  Conventions.lean     the two Ω₁ comparisons
  Iterated.lean        (82), repeated bit lengths, higher graphs,
                       both hierarchies and the arithmetic in (85)
  Elementary.lean      partial products, jumps and recursive lifting
  BinaryQuotients.lean exact identification of the lifted cuts
  Omitted.lean         omitted heights and successful quotient tests
                       given the additive and order data
  MissingValue.lean    failure at every positive level, J₂ everywhere
  FiniteFragment.lean  stability of bounded sentences for finite proofs
  CountLog.lean        bounded definition of L using Count
  Capped.lean          the alternative bounded graph and its cut
  Reversed.lean        the order example and exact multiplication
  Xtab.lean            proof trees, printing numerals and checking
                       every instance of a bounded universal
  ProofCodes.lean      bit lengths, lifting and the logical endpoint
  Guarded.lean         the first model argument and shifted logarithm
  Reported.lean        the leading bit test at width L(p)+1
  Words.lean           masks, substitution offsets, index term length
                       and positive numeral proofs
  FixedBasis.lean      the finite test, descent and size bounds for
                       the second argument

The generic arguments are checked over an arbitrary type U. The Nat
arguments verify arithmetic hypotheses on standard numbers. For each
fixed level the generic derivation expands into elementary first-order
inferences. Lean does not check a syntactic PA proof, construct the
nonstandard extension, or verify Willard's particular proof encoding.
The construction of the syntax, satisfaction arguments, specialization
of a uniform proof and nonstandard models are paper proofs. Each
companion states what is checked and which inputs it assumes.
See ../../codification/review/lfcs-growth.txt for the original
separation and ../../codification/registry/results.md
for the source registry.
