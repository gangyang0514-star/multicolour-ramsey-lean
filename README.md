# Multicolour Ramsey numbers and a conjecture of Morris

For every integer $r\ge 2$ and all sufficiently large $k$ depending on $r$,
the diagonal multicolour Ramsey number satisfies

$$R_r(k)\le r^{(r-c)k}=r^{rk}\exp(-ck\log r).$$

Here $c>0$ is independent of $r$. Taking $\delta=c\log 2$ gives
Morris's Conjecture 9.4 in his 2026 ICM survey.

## What the proof establishes

Start with [multicolour_ramsey_exact](Ramsey.lean#L15137). Its statement
uses only Lean and Mathlib definitions. The witnesses $c$ and $\lambda$
precede the quantifier over the number of colours. For each admissible
$k$, the witness $N$ is the **least** order forcing a monochromatic
clique on exactly $k$ vertices. The theorem gives both bounds for that
same $N$ and the explicit triple-exponential threshold for large $r$.

A colouring is a symmetric function on pairs of vertices of `Fin n`
with values in `Fin r`. Only distinct vertices are tested. The proof
of [forces_iff_finite](Ramsey.lean#L750) transfers both directions
between these colourings and the natural-number formulation of avoidance.
[ramsey_finite_spec](Ramsey.lean#L790) transports minimality.
The shorter [multicolour_ramsey](Ramsey.lean#L15062) remains available.

## Guide to the four-section manuscript

The numbering follows the 20-page version of *Multicolour Ramsey numbers
and a conjecture of Morris*. [AXLE.json](AXLE.json) identifies the
companion TeX and PDF by SHA-256.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Conjecture 1.1 | [MR.conjecture_1_1](Ramsey.lean#L15129) | A positive saving independent of the number of colours |
| Theorem 1.2 | [MR.theorem_1_2](Ramsey.lean#L15119) | The uniform power bound and its exponential form |
| Threshold (2.2) | [MR.ramsey_bound_explicit](Ramsey.lean#L15076) | A common constant with the stated threshold for every sufficiently large colour count |
| Proposition 2.1 | [MR.proposition_2_1](Ramsey.lean#L13689) | The [book bound](Ramsey.lean#L441) for unequal targets |
| Proposition 3.1 | [MR.proposition_3_1](Ramsey.lean#L13643) | Simultaneous selection under the moment and rectangle bounds |
| Lemma 3.2 | [MR.lemma_3_2](Ramsey.lean#L13561) | A single partition for all products of conditional cumulants |
| Lemma 3.3 | [MR.lemma_3_3](Ramsey.lean#L13600) | Good pairs of mass at least one half and a uniform complex characteristic-function estimate |
| Lemma 4.1 | [MR.lemma_4_1](Ramsey.lean#L13724) | The admissibility probability on all active colours |

### Section 2. Reduction to books

The [factorial cancellation](Ramsey.lean#L89) gives the
[one-step potential gain](Ramsey.lean#L307). The initial diagonal
calculation includes the [integral identity](Ramsey.lean#L638),
[quadratic lower bound](Ramsey.lean#L686) and
[page-set consequence](Ramsey.lean#L717). Strong induction on the
[sum of the targets](Ramsey.lean#L500) implements the minimal-counterexample
argument. An [extremal colouring](Ramsey.lean#L542) on $R_r(k)-1$
vertices gives the [multinomial estimate](Ramsey.lean#L571) before
the conversion to a power of $r$.

### Section 3. Selection

The [finite-span reduction](Ramsey.lean#L13504) handles real inner product
spaces of arbitrary dimension. The [sum of squares](Ramsey.lean#L13522)
is the coordinate form of (3.1). A [common partition](Ramsey.lean#L13415)
gives the [cumulant bound](Ramsey.lean#L11147) and supplies the moment
estimates carried from Lemma 3.2 to Lemma 3.3. The proof combines those
estimates with [relative Fourier error control](Ramsey.lean#L8119)
to obtain the [local probability bound](Ramsey.lean#L9279).

### Section 4. Book construction

The [page-minimum inequality](Ramsey.lean#L1684), [rectangle estimate](Ramsey.lean#L4103)
and [extension decrement](Ramsey.lean#L13750) control feasible
configurations. The [active-colour test](Ramsey.lean#L13703) agrees with
the full test after setting terminal kernels to zero. The
[book construction](Ramsey.lean#L5656) establishes the deterministic
estimates packaged in the hypotheses of Lemma 4.1.

### Small colour counts

Section 2 of the paper cites Balister et al. for each of the finitely many
small colour counts. Lean proves the needed estimate internally by
[adding unused colours](Ramsey.lean#L14953) and
[transferring the bound back](Ramsey.lean#L14980).
The [unconditional result](Ramsey.lean#L15045) discharges both ranges.
Auxiliary estimates sometimes use different arguments from the text.
The verification covers the formal statements and their mathematical
dependencies. It does not certify the historical discussion or bibliography.

## Verification

AXLE checked all 15,168 lines of [Ramsey.lean](Ramsey.lean) with Lean
4.37.0 and Mathlib. Both runs returned `okay = true` with zero errors,
warnings or failed declarations. The [audit](Audit.lean) inspects 66
axiom sets and 16 types. Each inspected proof uses exactly `propext`,
`Classical.choice` and `Quot.sound`.

| AXLE operation | Request ID |
| --- | --- |
| `check` | `1a0fd389-14c5-4526-aa04-d326a44ce790` |
| `verify_proof` | `9bc80ca1-b91c-49c5-be25-a9a291ac25ef` |

[AXLE.json](AXLE.json) records the two target statements, strict
options, diagnostics and hashes. Proof placeholders occur only in
the verifier's statement templates. The candidate has no placeholders
or new axioms. Both targets were checked with exact imports and types.

To repeat the Lean checks with Elan, run the following commands in the
project directory. The recorded runs were performed in AXLE.

```sh
lake update
lake exe cache get
lake build Ramsey
lake env lean Audit.lean
```

## AI assistance

OpenAI ChatGPT assisted with the arguments, manuscript revisions,
formalization and comparison between the manuscript and Lean.
AXLE ran the proof checks.
