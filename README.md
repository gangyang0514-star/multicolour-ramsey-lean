# Multicolour Ramsey numbers and a conjecture of Morris

This project gives a Lean 4 proof of Theorem 1.1. There is an absolute
$c>0$ such that, for every integer $r\ge 2$ and all $k\ge k_0(r)$,

$$R_r(k)\le r^{rk}\exp(-ck\log r)=r^{(r-c)k}.$$

The constant is chosen before the number of colours. The threshold for
the clique size may depend on that number.

## What to check first

The [final theorem](Ramsey.lean#L14661) states the bound directly in
terms of finite sets and functions. It uses only Mathlib notation and
types. The diagonal of the colouring is immaterial, since the conclusion
tests distinct vertices only.

```lean
theorem multicolour_ramsey :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, (n : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-c * k * Real.log r) ∧
        ∀ χ : Fin n → Fin n → Fin r, (∀ x y, χ x y = χ y x) →
          ∃ (i : Fin r) (Q : Finset (Fin n)), Q.card = k ∧
            ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i
```

[MR.ramsey_spec](Ramsey.lean#L458) proves that the Ramsey number is the
least forcing order. [MR.ramsey_bound](Ramsey.lean#L14644) gives the
bound for this number. [MR.finite_of_main](Ramsey.lean#L14600) passes to
the displayed statement, extracting exactly $k$ vertices.
[MR.morris](Ramsey.lean#L14648) gives the fixed-colour consequence
with a uniform positive saving, and [MR.root_limsup](Ramsey.lean#L14650)
bounds the exponential growth rate.

## Proof guide to the 30-page manuscript

The proof follows Sections 2–5 of *Multicolour Ramsey numbers and a
conjecture of Morris*. The two colour ranges use the same simultaneous
selection theorem. The five steps below explain how the formal
declarations fit together. Page numbers refer to `Ramsey_Lean_Aligned.pdf`.
The checksums in [AXLE.json](AXLE.json) identify the matching PDF,
TeX source and Lean file.

### 1. Reduction to books (Section 2, pp. 3–4)

The exact [multinomial ratio](Ramsey.lean#L88) gives the
[potential gain](Ramsey.lean#L306) for one book. The induction on the
[sum of the targets](Ramsey.lean#L499) is written as a minimal
counterexample in the paper. Both start the diagonal argument with
the [floor of the proposed upper bound](Ramsey.lean#L540).

### 2. Book construction (Section 3, pp. 5–14)

The book criterion groups several steps. The
[falling-factorial comparison](Ramsey.lean#L2498) and
[spine-length budget](Ramsey.lean#L3243) allow the choice of a
[maximal configuration](Ramsey.lean#L985). Its
[stability](Ramsey.lean#L732) and the [extension bound](Ramsey.lean#L1503)
supply the [local estimates](Ramsey.lean#L5398) for
[Lemma 3.1](Ramsey.lean#L5184). Applying Proposition 2.2 to the
resulting kernels gives [Proposition 2.1](Ramsey.lean#L5481).

### 3. Simultaneous selection (Section 4, pp. 14–25)

For Lemma 4.1, [indicator refinements](Ramsey.lean#L12703)
give an [energy increment](Ramsey.lean#L12907). A
[single partition](Ramsey.lean#L13263) controls all the required
monomials. The [counting estimate](Ramsey.lean#L10668) and
[partition-lattice identity](Ramsey.lean#L10686) give the
[cumulant product bound](Ramsey.lean#L10976) on a common pair of cells.
The [moment recurrence](Ramsey.lean#L12034) and
[characteristic-function comparison](Ramsey.lean#L7331) lead to the
Fourier integral estimate. [Induction on coordinate subsets](Ramsey.lean#L7945)
bounds the relative truncation error. The resulting
[probability bound](Ramsey.lean#L9106) yields
[Proposition 2.2](Ramsey.lean#L13340).

### 4. Fixed colours (Section 5, pp. 26–29)

Add unused colours, each with target one, and apply Proposition 2.2 in
the enlarged dimension to obtain [equation (5.2)](Ramsey.lean#L14530).
The [denominator comparison](Ramsey.lean#L13691) shows that
[returning to the original colours](Ramsey.lean#L13779) retains
at least half the exponential gain. The
[second induction](Ramsey.lean#L13446) preserves both (5.5) and (5.6).
This proves the [fixed-colour bound (5.1)](Ramsey.lean#L14557).

### 5. Conclusion (p. 29)

[Combining the two ranges](Ramsey.lean#L14644) gives a positive
constant independent of the number of colours. The paper cites
standard results directly and groups related declarations into
single arguments. The mathematical correspondence was reviewed
separately from the machine check of the Lean source.

## Verification

AXLE checked the full file with Lean 4.37.0 and Mathlib.
`verify_proof` compared the proof against the finite statement above
with strict import and type matching. It permitted no proof holes
or extra axioms. Both `check` and `verify_proof` succeeded with
no warnings, errors or failed declarations.

[Audit.lean](Audit.lean) contains 45 axiom checks and six type checks.
Every axiom check listed exactly `propext`, `Classical.choice`
and `Quot.sound`. [AXLE.json](AXLE.json) records the target, settings,
diagnostics, request identifiers and file checksums.

### Reproduce with Lake

With Elan installed, run these commands from the project directory.

```sh
lake update
lake exe cache get
lake build Ramsey
lake env lean Audit.lean
```

The toolchain and Mathlib revision are set in [lean-toolchain](lean-toolchain)
and [lakefile.toml](lakefile.toml). The recorded checks were performed
in AXLE. The commands above describe how to repeat the checks locally.

## AI assistance

OpenAI ChatGPT helped develop the arguments, draft and revise the
manuscript, write and debug the Lean formalization, and compare the
exposition with the checked proof. AXLE ran the Lean checks.
