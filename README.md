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

## Proof guide

The source is a single file so that the entire candidate can be
checked in one AXLE request. The links below point into that file.
The names in the middle column are searchable section headings.

| Argument | Sections | Role in the proof |
| --- | --- | --- |
| [Reduction to a book](Ramsey.lean#L428) | Multinomial, Gain, Outer | Establish the classical bound and iterate the gain while reducing unequal targets. |
| [Spines and pages](Ramsey.lean#L614) | Maximum, Page, LastDraw | Choose a maximal configuration and control the cost of extending a spine. |
| [Kernel hypotheses](Ramsey.lean#L4814) | Rectangle, Tails, Kernel, Stability | Verify the hypotheses needed for simultaneous selection in the candidate set. |
| [Proposition 2.1](Ramsey.lean#L5481) | Main | Deduce the book estimate from selection. A subset of common neighbours suffices for the lower bound. |
| [Partition and moments](Ramsey.lean#L13263) | Partition, Spectral, Mixed, Recurrence, CellMoments | Build a bounded partition and control the conditional cumulants used in the analytic estimates. |
| [Characteristic functions and integration](Ramsey.lean#L6918) | Characteristic, Fourier, Gaussian, LocalFourier | Estimate the projected characteristic functions and obtain a joint probability bound. |
| [Proposition 2.2](Ramsey.lean#L13340) | SelectionTheorem | Prove simultaneous selection for arbitrary finite probability laws, with the [stated threshold](Ramsey.lean#L1910). |
| [Remaining colours](Ramsey.lean#L14557) | SmallOuter, Padding, SmallProfile, SmallEstimates, SmallBridge, SmallRange | Deduce the estimate for every fixed smaller number of colours. |
| [Theorem 1.1](Ramsey.lean#L14637) | Finite, Result | Supply both inputs to the reduction and derive the unconditional conclusions. |

The formal argument has two principal differences from the manuscript.
For Lemma 4.1, [MR.Partition.exists_cuts](Ramsey.lean#L13263) constructs
the partition by successive indicator refinements and an energy
increment argument. For the finitely many smaller values of $r$,
[MR.padded_of_selection](Ramsey.lean#L14530) adds unused colours and
uses a separate near-diagonal book estimate. This proves the required
small-colour case internally, without assuming the cited theorem of
Balister et al. The verification covers these Lean arguments for the
stated results. It does not certify every intermediate calculation in
the prose proof.

## Verification

AXLE checked the complete source in its Lean 4.37.0 environment with
Mathlib. Both `check` and `verify_proof` returned success, with zero
errors, zero warnings and no failed declarations. The second call
compared the candidate against the finite statement above. No proof
holes or additional statement axioms were permitted.

[AXLE.json](AXLE.json) records the source checksum, target, request
identifiers, diagnostic messages and timings. For the first check,
the seven commands in [Audit.lean](Audit.lean) were appended to
`Ramsey.lean` after removing the import of the module itself. Each
reported exactly `propext`, `Classical.choice` and `Quot.sound`.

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

OpenAI ChatGPT was used to develop the mathematical arguments and to
write, debug and check the Lean formalization. AXLE ran the Lean checks.
