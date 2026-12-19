import Mathlib

/-!
# Multicolour Ramsey numbers and a conjecture of Morris

Theorem 1.2 and Conjecture 1.1, including minimality and the explicit
threshold for large r, are combined in `multicolour_ramsey_exact`.
Least forcing order: `MR.ramsey_bound`.
Selection for Gram kernels: `MR.proposition_3_1`.
The small-colour argument uses extra unused colours. The partition
argument uses successive indicator refinements.

Sections are self-contained in this file. Search for the section names
in the accompanying README to navigate the proof.
-/

/-! # Base -/
section
noncomputable section
namespace MR
open Finset

variable {r : ℕ}

/-- A colouring is only used off the diagonal. -/
def SymmetricColour (χ : ℕ → ℕ → Fin r) : Prop := ∀ x y, χ x y = χ y x

def Mono (χ : ℕ → ℕ → Fin r) (i : Fin r) (Q : Finset ℕ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i

def Avoid (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (b : Fin r → ℕ) : Prop :=
  ∀ i, ∀ Q ⊆ W, Mono χ i Q → Q.card ≤ b i

def mass (b : Fin r → ℕ) : ℕ := ∑ i, b i

def multi (b : Fin r → ℕ) : ℝ :=
  (Nat.factorial (mass b) : ℝ) / ∏ i, (Nat.factorial (b i) : ℝ)

def drop (b : Fin r → ℕ) (i : Fin r) (j : ℕ) : Fin r → ℕ :=
  Function.update b i (b i - j)

def Pages (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (i : Fin r)
    (Q P : Finset ℕ) : Prop :=
  Q ⊆ W ∧ Mono χ i Q ∧ P ⊆ W ∧ Disjoint Q P ∧ ∀ x ∈ Q, ∀ y ∈ P, χ x y = i

end MR
end
end

/-! # Progress -/
section
/-! The exact accounting in the book recursion of Section 2. -/
noncomputable section
namespace MR
open Finset

variable {r : ℕ}

/-- Removing a spine uses exactly its cardinality from the remaining targets. -/
theorem lower_mass (b : Fin r → ℕ) (i : Fin r) (j : ℕ) (hj : j ≤ b i) :
    mass (drop b i j) + j = mass b := by
  have hrest : ∑ k ∈ univ.erase i, drop b i j k = ∑ k ∈ univ.erase i, b k := by
    apply sum_congr rfl
    intro k hk
    exact Function.update_of_ne (mem_erase.mp hk).1 _ _
  unfold mass
  rw [← add_sum_erase univ (drop b i j) (mem_univ i),
      ← add_sum_erase univ b (mem_univ i), hrest]
  simp only [drop, Function.update_self]
  omega

/-- Only one factorial in the denominator changes. -/
private theorem progress_denom (b : Fin r → ℕ) (i : Fin r) (j : ℕ) (hj : j ≤ b i) :
    (∏ k, (Nat.factorial (drop b i j k) : ℝ)) * (Nat.descFactorial (b i) j : ℝ) =
    ∏ k, (Nat.factorial (b k) : ℝ) := by
  have hrest : (∏ k ∈ univ.erase i, (Nat.factorial (drop b i j k) : ℝ)) =
      ∏ k ∈ univ.erase i, (Nat.factorial (b k) : ℝ) := by
    apply prod_congr rfl
    intro k hk
    rw [drop, Function.update_of_ne (mem_erase.mp hk).1]
  rw [← mul_prod_erase univ (fun k => (Nat.factorial (drop b i j k) : ℝ)) (mem_univ i),
      ← mul_prod_erase univ (fun k => (Nat.factorial (b k) : ℝ)) (mem_univ i), hrest]
  have h : ((b i - j).factorial : ℝ) * (Nat.descFactorial (b i) j : ℝ) =
      (Nat.factorial (b i) : ℝ) := by exact_mod_cast Nat.factorial_mul_descFactorial hj
  simp only [drop, Function.update_self]
  rw [mul_right_comm, h]

/-- The falling-factorial correction is exact for every choice of unequal targets. -/
theorem multi_drop (b : Fin r → ℕ) (i : Fin r) (j : ℕ) (hj : j ≤ b i) :
    multi (drop b i j) = multi b * (Nat.descFactorial (b i) j : ℝ) /
      (Nat.descFactorial (mass b) j : ℝ) := by
  have hmass := lower_mass b i j hj
  have hjm : j ≤ mass b := by omega
  have hnum : (Nat.factorial (mass (drop b i j)) : ℝ) *
      (Nat.descFactorial (mass b) j : ℝ) = (Nat.factorial (mass b) : ℝ) := by
    rw [← Nat.sub_eq_of_eq_add hmass.symm]
    exact_mod_cast Nat.factorial_mul_descFactorial hjm
  have hi : (Nat.descFactorial (b i) j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hj).ne'
  have hB : (Nat.descFactorial (mass b) j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hjm).ne'
  unfold multi
  rw [← progress_denom b i j hj, ← hnum]
  field_simp

/-- Any clique on the pages in the spine colour extends by the entire spine. -/
theorem pages_avoid {χ : ℕ → ℕ → Fin r} {W Q P : Finset ℕ} {b : Fin r → ℕ} {i : Fin r}
    (hs : SymmetricColour χ) (ha : Avoid χ W b) (hp : Pages χ W i Q P) :
    Avoid χ P (drop b i Q.card) := by
  obtain ⟨hQ, hmono, hP, hd, hc⟩ := hp
  intro a S hS hmonoS
  by_cases h : a = i
  · subst a
    have hQS : Mono χ i (Q ∪ S) := by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact hmono x hx y hy hxy
      · exact hc x hx y (hS hy)
      · rw [hs x y]
        exact hc y hy x (hS hx)
      · exact hmonoS x hx y hy hxy
    have hsize := ha i (Q ∪ S) (union_subset hQ (hS.trans hP)) hQS
    rw [card_union_of_disjoint (hd.mono_right hS)] at hsize
    rw [drop, Function.update_self]
    omega
  · rw [drop, Function.update_of_ne h]
    exact ha a S (hS.trans hP) hmonoS

end MR
end
end

/-! # Multinomial -/
section
noncomputable section
namespace MR
open Finset

variable {r : ℕ}

private theorem multiRec_one_le (b : Fin r → ℕ) : 1 ≤ multi b := by
  have hp : 0 < ∏ i, ((b i).factorial : ℝ) := by
    apply Finset.prod_pos
    intro i _
    exact_mod_cast Nat.factorial_pos (b i)
  rw [multi, le_div_iff₀ hp, one_mul, ← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (mass b))
    (Nat.prod_factorial_dvd_factorial_sum univ b)

/-- Multinomial Ramsey bound in avoidance form, including empty vertex sets.
The colour classes at a single vertex partition the remaining vertices. -/
theorem classical_bound (hr : 2 ≤ r) (χ : ℕ → ℕ → Fin r) (hs : SymmetricColour χ)
    (W : Finset ℕ) (b : Fin r → ℕ) (ha : Avoid χ W b) :
    (W.card : ℝ) + 1 ≤ multi b := by
  induction W using Finset.strongInductionOn generalizing b with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with hW | ⟨x, hx⟩
    · simpa [hW] using multiRec_one_le b
    let N (i : Fin r) := (W.erase x).filter (fun y => χ x y = i)
    have hsing (i : Fin r) : Mono χ i {x} := by
      simp [Mono]
    have hb (i : Fin r) : 1 ≤ b i := by
      simpa using ha i {x} (singleton_subset_iff.mpr hx) (hsing i)
    have hbound (i : Fin r) : ((N i).card : ℝ) + 1 ≤ multi (drop b i 1) := by
      have hp : Pages χ W i {x} (N i) := by
        refine ⟨singleton_subset_iff.mpr hx, hsing i, ?_, ?_, ?_⟩
        · exact (filter_subset _ _).trans (erase_subset x W)
        · simp [N]
        · intro y hy z hz
          rw [mem_singleton.mp hy]
          exact (mem_filter.mp hz).2
      have hlt : N i ⊂ W :=
        Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hx)
      apply ih (N i) hlt (drop b i 1)
      simpa only [card_singleton] using pages_avoid hs ha hp
    have hmass : 0 < (mass b : ℝ) := by
      have h0 : 0 < mass b := Finset.sum_pos (fun i _ => hb i)
        ⟨⟨0, by omega⟩, mem_univ _⟩
      exact_mod_cast h0
    have hrec : ∑ i, multi (drop b i 1) = multi b := by
      simp_rw [fun i => multi_drop b i 1 (hb i), Nat.descFactorial_one]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum]
      change multi b * (mass b : ℝ) / mass b = multi b
      exact mul_div_cancel_right₀ _ hmass.ne'
    have hpartition : ∑ i, (N i).card = (W.erase x).card := by
      exact (Finset.card_eq_sum_card_fiberwise (f := χ x)
        (s := W.erase x) (t := univ) (fun y _ => mem_univ _)).symm
    have hsum := Finset.sum_le_sum (s := univ) (fun i _ => hbound i)
    rw [hrec, Finset.sum_add_distrib, ← Nat.cast_sum, hpartition] at hsum
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hxcard : ((W.erase x).card : ℝ) + 1 = W.card := by
      exact_mod_cast card_erase_add_one hx
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith

end MR
end
end

/-! # Size -/
section
noncomputable section
namespace MR
open Finset

/-- The last block of r factors in (r(K+1))! costs at most (r(K+1))^r. -/
private theorem size_diag_factorial (r K : ℕ) :
    (r * K).factorial ≤ r ^ (r * K) * K.factorial ^ r := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, ← Nat.factorial_mul_ascFactorial]
    calc
      _ ≤ r ^ (r * K) * K.factorial ^ r * (r * K + r) ^ r :=
        Nat.mul_le_mul ih (Nat.ascFactorial_le_pow_add _ _)
      _ = r ^ (r * K + r) * (K + 1).factorial ^ r := by
        rw [show r * K + r = r * (K + 1) by ring, Nat.factorial_succ,
          mul_pow, mul_pow, Nat.mul_succ, pow_add]
        ring

/-- The diagonal multinomial coefficient is at most the number of all words. -/
theorem multi_upper (r K : ℕ) (hr : 2 ≤ r) :
    multi (fun _ : Fin r => K) ≤ (r : ℝ) ^ (r * K) := by
  -- The inequality holds also for r = 0 or 1. Use the same range as the main theorem.
  have _ := hr
  have hK : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  simp only [multi, mass, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, prod_const]
  apply (div_le_iff₀ (pow_pos hK r)).2
  exact_mod_cast size_diag_factorial r K

/-- In the unequal case use the term of degree B in exp(B) to bound B! below. -/
theorem log_multi_lower {r K : ℕ} (b : Fin r → ℕ)
    (hK : 0 < K) (hB : 0 < mass b) (hb : ∀ i, b i ≤ K) :
    (mass b : ℝ) * (Real.log ((mass b : ℝ) / K) - 1) ≤ Real.log (multi b) := by
  have hBR : 0 < (mass b : ℝ) := by exact_mod_cast hB
  have hKR : 0 < (K : ℝ) := by exact_mod_cast hK
  have hfac : 0 < ((mass b).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hprod : 0 < ∏ i, ((b i).factorial : ℝ) := by
    apply prod_pos
    intro i _
    exact_mod_cast Nat.factorial_pos (b i)
  have hnum := Real.log_le_log (div_pos (pow_pos hBR (mass b)) hfac)
    (Real.pow_div_factorial_le_exp (mass b : ℝ) hBR.le (mass b))
  rw [Real.log_div (pow_pos hBR _).ne' hfac.ne', Real.log_pow, Real.log_exp] at hnum
  have hdenNat : (∏ i, (b i).factorial) ≤ K ^ mass b := by
    rw [mass, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun i _ =>
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hb i) _)
  have hden := Real.log_le_log hprod
    (show (∏ i, ((b i).factorial : ℝ)) ≤ (K : ℝ) ^ mass b by exact_mod_cast hdenNat)
  rw [Real.log_pow] at hden
  rw [multi, Real.log_div hfac.ne' hprod.ne', Real.log_div hBR.ne' hKR.ne']
  linarith

/-- The slack in the size hypothesis dominates both the initial deficit and log 2. -/
theorem size_log_margin {r K : ℕ} {η : ℝ}
    (hK : 0 < K) (hr : 2 ≤ r) (hη : η ≤ 1 / 100) :
    η * K * Real.log r + Real.log 2 < (r : ℝ) * K / Real.log r := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hR : (1 : ℝ) < r := by exact_mod_cast hr
  have hs := Real.log_pos hR
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have he := Real.sum_le_exp_of_nonneg hs.le 3
  rw [Real.exp_log (by linarith : (0 : ℝ) < r)] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  apply (lt_div_iff₀ hs).2
  calc
    _ = η * (K * (Real.log r) ^ 2) + Real.log 2 * Real.log r := by ring
    _ ≤ 1 / 100 * (K * (Real.log r) ^ 2) + K * Real.log r :=
      add_le_add (mul_le_mul_of_nonneg_right hη (by positivity))
        (mul_le_mul_of_nonneg_right (hlog2.trans hK') hs.le)
    _ < (1 + Real.log r + Real.log r ^ 2 / 2) * K := by
      nlinarith [show 0 ≤ (K : ℝ) * (Real.log r) ^ 2 by positivity]
    _ ≤ (r : ℝ) * K := mul_le_mul_of_nonneg_right he (by positivity)

end MR
end
end

/-! # Gain -/
section
noncomputable section
namespace MR
open Real Finset
variable {r K : ℕ}

/-- Logarithmic excess over the multinomial threshold. -/
def potential (W : Finset ℕ) (b : Fin r → ℕ) : ℝ :=
  log ((W.card : ℝ) + 1) - log (multi b)

theorem multi_positive (b : Fin r → ℕ) : 0 < multi b := by
  unfold multi
  apply div_pos
  · exact_mod_cast Nat.factorial_pos _
  · apply prod_pos
    intro i _
    exact_mod_cast Nat.factorial_pos (b i)

theorem potential_nonpos (hr : 2 ≤ r) {χ : ℕ → ℕ → Fin r}
    (hs : SymmetricColour χ) {W : Finset ℕ} {b : Fin r → ℕ}
    (ha : Avoid χ W b) : potential W b ≤ 0 := by
  exact sub_nonpos.mpr (log_le_log (by positivity) (classical_bound hr χ hs W b ha))

/-- Under the page bound, removing a spine increases the potential by at least z.
The comparison of cardinalities accounts for both additive ones in the potential. -/
theorem potential_gain (W P : Finset ℕ) (b : Fin r → ℕ) (i : Fin r) (j : ℕ) (z : ℝ)
    (hW : W.Nonempty) (hP : P ⊆ W) (hj : j ≤ b i)
    (hgain : (W.card : ℝ) * exp z * (Nat.descFactorial (b i) j : ℝ) /
      (Nat.descFactorial (mass b) j : ℝ) ≤ P.card) :
    P.Nonempty ∧ potential W b + z ≤ potential P (drop b i j) := by
  have hw : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hW
  have hm := multi_positive b
  have hm' := multi_positive (drop b i j)
  have hmul : (W.card : ℝ) * exp z * multi (drop b i j) ≤ (P.card : ℝ) * multi b := by
    rw [multi_drop b i j hj]
    calc
      _ = (W.card * exp z * (Nat.descFactorial (b i) j : ℝ) /
        (Nat.descFactorial (mass b) j : ℝ)) * multi b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgain hm.le
  have hleft := mul_pos (mul_pos hw (exp_pos z)) hm'
  have hp : 0 < (P.card : ℝ) := pos_of_mul_pos_left (hleft.trans_le hmul) hm.le
  refine ⟨card_pos.mp (by exact_mod_cast hp), ?_⟩
  have hlog := log_le_log hleft hmul
  rw [log_mul (mul_pos hw (exp_pos z)).ne' hm'.ne', log_mul hw.ne' (exp_pos z).ne',
    log_exp, log_mul hp.ne' hm.ne'] at hlog
  have hcard : (P.card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hP
  have hcross : ((W.card : ℝ) + 1) * P.card ≤ (W.card : ℝ) * (P.card + 1) := by
    nlinarith
  have hshift := log_le_log (by positivity) hcross
  rw [log_mul (by positivity) hp.ne', log_mul hw.ne' (by positivity)] at hshift
  unfold potential
  linarith only [hlog, hshift]

/-- The lower bound on potential supplies the size condition for the next book. -/
theorem size_for_step {η : ℝ} (hr : 2 ≤ r) (hK : 0 < K) (hη : η ≤ 1/100)
    {W : Finset ℕ} {b : Fin r → ℕ} (hW : W.Nonempty) (hb : ∀ i, b i ≤ K)
    (hB : (r : ℝ) * K / log r < (mass b : ℝ))
    (hpsi : -(η * K * log r) ≤ potential W b) :
    (mass b : ℝ) * (log ((mass b : ℝ) / K) - 2) ≤ log W.card := by
  have hlog := log_pos (show (1 : ℝ) < r by exact_mod_cast hr)
  have hm : 0 < (mass b : ℝ) := lt_trans (by positivity) hB
  have hM := log_multi_lower b hK (by exact_mod_cast hm) hb
  have hmargin := (size_log_margin hK hr hη).trans hB
  have hw : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hW
  have h1 : (1 : ℝ) ≤ W.card := by exact_mod_cast card_pos.mpr hW
  have hcard : (W.card : ℝ) + 1 ≤ 2 * W.card := by linarith
  have hshift := log_le_log (by positivity) hcard
  rw [log_mul (by norm_num) hw.ne'] at hshift
  unfold potential at hpsi
  linarith only [hshift, hM, hpsi, hmargin]

end MR
end
end

/-! # Uniform -/
section
namespace MR

/-- The threshold in k can depend on the number of colours. -/
def Rate (R : ℕ → ℕ → ℕ) (r : ℕ) (c : ℝ) : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    (R r k : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-c * k * Real.log r)

private theorem size_rate_mono {R : ℕ → ℕ → ℕ} {r : ℕ} {c d : ℝ}
    (hr : 2 ≤ r) (hcd : c ≤ d) (hd : Rate R r d) : Rate R r c := by
  obtain ⟨k₀, hk₀⟩ := hd
  refine ⟨k₀, fun k hk => (hk₀ k hk).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_pos (show (1 : ℝ) < r by exact_mod_cast hr)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hcd) (by positivity)) hlog.le

/-- Lower the cut-off one colour at a time, retaining a positive common saving. -/
theorem uniform_rate (R : ℕ → ℕ → ℕ) (r₀ : ℕ) (η : ℝ) (he : 0 < η)
    (hl : ∀ r, 2 ≤ r → r₀ ≤ r → Rate R r η)
    (hs : ∀ r : ℕ, 2 ≤ r → r < r₀ → ∃ δ : ℝ, 0 < δ ∧
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        (R r k : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-δ * k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ r, 2 ≤ r → Rate R r c := by
  induction r₀ generalizing η with
  | zero => exact ⟨η, he, fun r hr => hl r hr (Nat.zero_le r)⟩
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨δ, hδ, k₀, hk₀⟩ := hs n hn (Nat.lt_succ_self n)
      have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
      let c := min η (δ / Real.log n)
      have hc : 0 < c := lt_min he (div_pos hδ hlog)
      have hcn : c * Real.log n ≤ δ := (le_div_iff₀ hlog).mp (min_le_right _ _)
      apply ih c hc
      · intro r hr hnr
        rcases eq_or_lt_of_le hnr with h | h
        · subst r
          refine ⟨k₀, fun k hk => (hk₀ k hk).trans ?_⟩
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          calc
            -δ * k ≤ -(c * Real.log n) * k :=
              mul_le_mul_of_nonneg_right (neg_le_neg hcn) (by positivity)
            _ = -c * k * Real.log n := by ring
        · exact size_rate_mono hr (min_le_left _ _) (hl r hr h)
      · exact fun r hr h => hs r hr (Nat.lt_succ_of_lt h)
    · exact ⟨η, he, fun r hr => hl r hr (by omega)⟩

/-- Since log r is at least log 2, c times log 2 works for all colour counts. -/
theorem morris_of_uniform (R : ℕ → ℕ → ℕ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ r, 2 ≤ r → Rate R r c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (R r k : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-δ * k) := by
  obtain ⟨c, hc, hcR⟩ := h
  refine ⟨c * Real.log 2, mul_pos hc (Real.log_pos (by norm_num)), ?_⟩
  intro r hr
  obtain ⟨k₀, hk₀⟩ := hcR r hr
  refine ⟨k₀, fun k hk => (hk₀ k hk).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlog : Real.log 2 ≤ Real.log r :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  calc
    -c * k * Real.log r = -(c * Real.log r) * k := by ring
    _ ≤ -(c * Real.log 2) * k := mul_le_mul_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_left hlog hc.le)) (by positivity)

end MR
end

/-! # Outer -/
section
/-! The proof of the reduction to a single book. -/
noncomputable section
namespace MR
open Finset Real

variable {r K : ℕ}

def rho (r : ℕ) (η : ℝ) : ℝ := η * (log r + 4) / r

/-- Proposition 2.1. A subset of all common neighbours suffices. -/
def BookStep (r K : ℕ) (η : ℝ) : Prop :=
  ∀ (χ : ℕ → ℕ → Fin r), SymmetricColour χ →
  ∀ (W : Finset ℕ) (b : Fin r → ℕ), W.Nonempty →
    (∀ i, 0 < b i) → (∀ i, b i ≤ K) → Avoid χ W b →
    (r : ℝ) * K / log r < (mass b : ℝ) →
    (mass b : ℝ) * (log ((mass b : ℝ) / K) - 2) ≤ log W.card →
    ∃ (i : Fin r) (Q P : Finset ℕ), Pages χ W i Q P ∧
      0 < Q.card ∧ Q.card ≤ b i ∧
      (W.card : ℝ) * exp (rho r η * Q.card) *
       (Nat.descFactorial (b i) Q.card : ℝ) /
       (Nat.descFactorial (mass b) Q.card : ℝ) ≤ P.card

def Forces (r k n : ℕ) : Prop :=
  ∀ χ : ℕ → ℕ → Fin r, SymmetricColour χ →
    ¬ Avoid χ (range n) (fun _ => k-1)

def ramsey (r k : ℕ) : ℕ := sInf {n | Forces r k n}

theorem ramsey_spec (r k : ℕ) (hr : 2 ≤ r) :
    IsLeast {n | Forces r k n} (ramsey r k) := by
  have hex : {n | Forces r k n}.Nonempty := by
    refine ⟨r^(r*(k-1)), ?_⟩
    intro χ hs ha
    have h := (classical_bound hr χ hs _ _ ha).trans (multi_upper r (k-1) hr)
    rw [card_range] at h
    push_cast at h
    linarith
  exact ⟨Nat.sInf_mem hex, fun _ hn => Nat.sInf_le hn⟩

theorem targets_pos {χ : ℕ → ℕ → Fin r} {W : Finset ℕ} {b : Fin r → ℕ}
    (hw : W.Nonempty) (ha : Avoid χ W b) (i : Fin r) : 0 < b i := by
  obtain ⟨x, hx⟩ := hw
  have h := ha i {x} (singleton_subset_iff.mpr hx) (by
    intro a ha b hb hab
    simp only [mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim)
  rw [card_singleton] at h
  exact h

/-- Total gain when the recursion reaches its stopping region. -/
theorem terminal_gain {η : ℝ} (hr : 2 ≤ r) (hs : 2 ≤ log (r:ℝ)) (he : 0 < η)
    (hK : 0 < K) (B : ℕ) (hb : (B:ℝ) ≤ (r:ℝ)*K/log r) :
    η * K * log r < rho r η * ((r:ℝ)*K - B) := by
  have hr0 : (0:ℝ) < r := by positivity
  have hK0 : (0:ℝ) < K := by positivity
  have hs0 : 0 < log (r:ℝ) := by linarith
  have hp : 0 < rho r η := by unfold rho; positivity
  have hdiv : 4 / log (r:ℝ) ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
  calc
    _ < η * K * log r + η * K * (3 - 4 / log r) :=
      lt_add_of_pos_right _ (by have : 0 < 3 - 4 / log (r:ℝ) := by linarith
                                positivity)
    _ = rho r η * ((r:ℝ)*K - (r:ℝ)*K/log r) := by
      unfold rho
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hp.le

/-- A counterexample with this surplus cannot occur at any stage of the recursion. -/
theorem eliminate_surplus {η : ℝ} (hr : 2 ≤ r) (hs : 2 ≤ log (r : ℝ))
    (he : 0 < η) (he' : η ≤ 1/100) (hk : 0 < K) (book : BookStep r K η)
    {χ : ℕ → ℕ → Fin r} (hsym : SymmetricColour χ)
    (W : Finset ℕ) (b : Fin r → ℕ) (hw : W.Nonempty)
    (hb : ∀ i, b i ≤ K) (ha : Avoid χ W b)
    (hi : rho r η * ((r:ℝ) * K - mass b) - η * K * log r < potential W b) :
    False := by
  induction hnMass : mass b using Nat.strong_induction_on generalizing W b with
  | ind n ih =>
    by_cases hstop : (mass b:ℝ) ≤ (r:ℝ)*K/log r
    · linarith [terminal_gain hr hs he hk _ hstop, potential_nonpos hr hsym ha]
    have hm : mass b ≤ r*K := by
      simpa [mass] using sum_le_sum (s := univ) (fun i _ => hb i)
    have hnn : 0 ≤ (r:ℝ)*K - mass b := sub_nonneg.mpr (by exact_mod_cast hm)
    have hrho : 0 ≤ rho r η := by
      unfold rho
      have : 0 < log (r:ℝ) := by linarith
      positivity
    have hψ : -(η * K * log r) ≤ potential W b := by linarith [mul_nonneg hrho hnn]
    have hn := size_for_step hr hk he' hw hb (lt_of_not_ge hstop) hψ
    obtain ⟨i,Q,P,hp,hq,hbq,hgain⟩ :=
      book χ hsym W b hw (targets_pos hw ha) hb ha (lt_of_not_ge hstop) hn
    have hnext := pages_avoid hsym ha hp
    obtain ⟨hPn,hstep⟩ := potential_gain W P b i Q.card _ hw hp.2.2.1 hbq hgain
    have hsum := lower_mass b i Q.card hbq
    have hb' : ∀ a, drop b i Q.card a ≤ K := by
      intro a
      by_cases ha' : a = i
      · subst a
        rw [drop, Function.update_self]
        exact (Nat.sub_le _ _).trans (hb i)
      · rw [drop, Function.update_of_ne ha']
        exact hb a
    have heq : (mass (drop b i Q.card) : ℝ) + Q.card = mass b := by exact_mod_cast hsum
    have hi' : rho r η * ((r:ℝ)*K - mass (drop b i Q.card)) - η*K*log r <
        potential P (drop b i Q.card) := by
      rw [← heq] at hi
      linarith
    exact ih _ (show mass (drop b i Q.card) < n by omega)
      P (drop b i Q.card) hPn hb' hnext hi' rfl

/-- The extremal colouring used in Section 2 has exactly R_r(K+1) - 1 vertices. -/
theorem extremal_colouring (hr : 2 ≤ r) (hK : 0 < K) :
    ∃ (χ : ℕ → ℕ → Fin r) (W : Finset ℕ), SymmetricColour χ ∧ W.Nonempty ∧
      Avoid χ W (fun _ => K) ∧ W.card + 1 = ramsey r (K+1) := by
  let n := ramsey r (K+1)
  have hspec := ramsey_spec r (K+1) hr
  have hn : 1 < n := by
    by_contra! h
    let i : Fin r := ⟨0, by omega⟩
    apply hspec.1 (fun _ _ => i) (fun _ _ => rfl)
    intro _ Q hQ _
    have hcard := card_le_card hQ
    rw [card_range] at hcard
    change Q.card ≤ K + 1 - 1
    change ramsey r (K+1) ≤ 1 at h
    omega
  have hbad : ¬ Forces r (K+1) (n-1) := by
    intro hh
    have : n ≤ n - 1 := hspec.2 (show n - 1 ∈ {m | Forces r (K+1) m} from hh)
    omega
  unfold Forces at hbad
  push Not at hbad
  obtain ⟨χ,hχ,ha⟩ := hbad
  refine ⟨χ, range (n-1), hχ, card_pos.mp (by rw [card_range]; omega), ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using ha
  · rw [card_range]
    exact Nat.sub_add_cancel (by omega : 1 ≤ n)

/-- The intermediate multinomial estimate, with the full saving before
the replacement of the factorial ratio by a power of r. -/
theorem multinomial_of_book {η : ℝ} (hr : 2 ≤ r) (hs : 2 ≤ log (r : ℝ))
    (he : 0 < η) (he' : η ≤ 1/100) (hk : 0 < K) (book : BookStep r K η) :
    (ramsey r (K+1) : ℝ) ≤ multi (fun _ : Fin r => K) * exp (-η * K * log r) := by
  obtain ⟨χ,W,hχ,hw,ha,hcard⟩ := extremal_colouring hr hk
  have hm : mass (fun _ : Fin r => K) = r*K := by simp [mass]
  have h : potential W (fun _ : Fin r => K) ≤
      rho r η * ((r:ℝ) * K - mass (fun _ : Fin r => K)) - η * K * log r :=
    le_of_not_gt (eliminate_surplus hr hs he he' hk book hχ W _ hw (fun _ => le_rfl) ha)
  rw [potential, hm, Nat.cast_mul, sub_self, mul_zero] at h
  rw [← hcard, Nat.cast_add, Nat.cast_one]
  have hp := multi_positive (fun _ : Fin r => K)
  apply (log_le_log_iff (by positivity) (mul_pos hp (exp_pos _))).mp
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
  linarith only [h]

theorem diagonal_of_book {η : ℝ} (hr : 2 ≤ r) (hs : 2 ≤ log (r : ℝ))
    (he : 0 < η) (he' : η ≤ 1/100) (hk : 0 < K) (book : BookStep r K η) :
    (ramsey r (K+1) : ℝ) ≤ (r:ℝ)^(r*(K+1)) * exp (-η * (K+1 : ℝ) * log r) := by
  refine (multinomial_of_book hr hs he he' hk book).trans ?_
  refine (mul_le_mul_of_nonneg_right (multi_upper r K hr) (exp_pos _).le).trans ?_
  have hr1 : (1:ℝ) < r := by exact_mod_cast hr
  have hpos : 0 ≤ ((r:ℝ) - η) * log r := mul_nonneg (by linarith) (by linarith)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by positivity) (exp_pos _).ne',
    log_pow, log_pow, log_exp, log_exp]
  push_cast
  linarith only [hpos]

/-- The fixed-colour bound obtained by adding unused colours in the auxiliary padding argument. -/
def SmallColours (r₀ : ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → r < r₀ → ∃ δ : ℝ, 0 < δ ∧
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (ramsey r k : ℝ) ≤ (r : ℝ) ^ (r * k) * exp (-δ * k)

/-- An exact statement of the target, with the uniform constant outside ∀ r. -/
def MainStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ r, 2 ≤ r → Rate ramsey r c

def MorrisStatement : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    (ramsey r k : ℝ) ≤ (r : ℝ) ^ (r*k) * exp (-δ * k)

/-- The whole reduction of Section 2. The two inputs are discharged in the final section. -/
theorem main_of_book {r₀ : ℕ} {η : ℝ} (hs : 2 ≤ log (r₀:ℝ))
    (hr₀ : 2 ≤ r₀) (he : 0 < η) (he' : η ≤ 1/100)
    (hb : ∀ r, r₀ ≤ r → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → BookStep r K η)
    (hsmall : SmallColours r₀) : MainStatement := by
  refine uniform_rate ramsey r₀ η he ?_ hsmall
  intro r hr h
  have hs' := hs.trans (Real.log_le_log (by positivity) (show (r₀ : ℝ) ≤ r by exact_mod_cast h))
  obtain ⟨k₀, hk⟩ := hb r h
  refine ⟨k₀ + 2, ?_⟩
  rintro (_|K) hk'
  · omega
  · simpa only [Nat.cast_add, Nat.cast_one] using
      diagonal_of_book hr hs' he he' (show 0 < K by omega) (hk K (by omega))

theorem morris_of_main (h : MainStatement) : MorrisStatement :=
  morris_of_uniform ramsey h

end MR
end
end

namespace MR
open Finset Real

/-- The exact integral formula following (2.1), including an empty spine. -/
theorem diagonal_log_integrals {r K j : ℕ} (hr : 0 < r) (hj : j ≤ K) :
    log (((r : ℝ)⁻¹)^j * ((r*K).descFactorial j : ℝ) / (K.descFactorial j : ℝ)) =
      ∑ h ∈ range j, ∫ u in (h : ℝ) / (r*K : ℝ)..(h : ℝ) / K, 1 / (1-u) := by
  let f (h : ℕ) := (r : ℝ)⁻¹ * ((r*K - h : ℕ) : ℝ) / ((K-h : ℕ) : ℝ)
  have hprod : (∏ h ∈ range j, f h) =
      ((r : ℝ)⁻¹)^j * ((r*K).descFactorial j : ℝ) / (K.descFactorial j : ℝ) := by
    simp only [f, prod_div_distrib, prod_mul_distrib, prod_const, card_range,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hle : K ≤ r*K := Nat.le_mul_of_pos_left K hr
  have hf (h : ℕ) (hh : h ∈ range j) : f h ≠ 0 := by
    have h₁ := (mem_range.mp hh).trans_le hj
    have h₂ := h₁.trans_le hle
    unfold f
    have : 0 < r*K - h := Nat.sub_pos_of_lt h₂
    have : 0 < K - h := Nat.sub_pos_of_lt h₁
    positivity
  rw [← hprod, Real.log_prod hf]
  refine sum_congr rfl fun h hh => ?_
  have hhK := (mem_range.mp hh).trans_le hj
  have hhr := hhK.trans_le hle
  have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hrK : (h : ℝ) < r * (K : ℝ) := by exact_mod_cast hhr
  have hk : (h : ℝ) < K := by exact_mod_cast hhK
  have h₁ := sub_pos.mpr ((div_lt_one hK).mpr hk)
  have h₂ := sub_pos.mpr ((div_lt_one (by positivity)).mpr hrK)
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => 1/u) 1,
      integral_one_div (Set.notMem_uIcc_of_lt h₁ h₂)]
  congr 1
  unfold f
  rw [Nat.cast_sub hhr.le, Nat.cast_mul, Nat.cast_sub hhK.le]
  field_simp

/-- The integrand in the preceding formula is at least one on each interval. -/
private theorem diagonal_integral_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    b - a ≤ ∫ u in a..b, 1 / (1-u) := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / (1-u)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ hu => (sub_pos.mpr (hu.2.trans_lt hb)).ne')
  calc
    b - a = ∫ _u : ℝ in a..b, (1 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    _ ≤ _ := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      hcont.intervalIntegrable (fun _ hu =>
        (one_le_div (sub_pos.mpr (hu.2.trans_lt hb))).mpr
          (sub_le_self _ (ha.trans hu.1)))

/-- The quadratic gain from a spine of length j for equal initial targets. -/
theorem diagonal_log_gain {r K j : ℕ} (hr : 0 < r) (hj : j ≤ K) :
    (1 - 1 / (r : ℝ)) * ((j : ℝ) * ((j : ℝ) - 1) / (2 * K)) ≤
      log (((r : ℝ)⁻¹)^j * ((r*K).descFactorial j : ℝ) / (K.descFactorial j : ℝ)) := by
  rw [diagonal_log_integrals hr hj]
  have hsum (n : ℕ) : (∑ h ∈ range n, (h : ℝ)) = (n : ℝ)*((n : ℝ)-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  calc
    _ = ∑ h ∈ range j, ((1 - 1 / (r : ℝ)) / K * (h : ℝ)) := by
      rw [← mul_sum, hsum]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro h hh
      have hhK := (mem_range.mp hh).trans_le hj
      have hK : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      have hrK : (K : ℝ) ≤ (r : ℝ) * K := by exact_mod_cast Nat.le_mul_of_pos_left K hr
      rw [show (1 - 1 / (r : ℝ)) / K * h = (h : ℝ) / K - (h : ℝ) / (r*K : ℝ) by
        field_simp]
      exact diagonal_integral_lower (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hK hrK)
        ((div_lt_one hK).mpr (by exact_mod_cast hhK))

end MR

namespace MR
open Finset Real

/-- The gain in the logarithm of size divided by the multinomial coefficient
when the initial targets are all K and the pages have size at least N/r^j. -/
theorem diagonal_page_gain {r K j : ℕ} (i : Fin r) (hj : j ≤ K)
    {N P : ℝ} (hN : 0 < N) (hP : N * ((r : ℝ)⁻¹)^j ≤ P) :
    (1 - 1 / (r : ℝ)) * ((j : ℝ) * ((j : ℝ) - 1) / (2 * K)) ≤
      log (P / multi (drop (fun _ : Fin r => K) i j)) -
      log (N / multi (fun _ : Fin r => K)) := by
  have hr : 0 < r := i.pos
  let b : Fin r → ℕ := fun _ => K
  have hm : mass b = r*K := by simp [mass, b]
  have hd : 0 < (K.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  have hf : 0 < ((r*K).descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans (Nat.le_mul_of_pos_left K hr))
  have hb := multi_positive b
  have hb' := multi_positive (drop b i j)
  apply (diagonal_log_gain hr hj).trans
  rw [le_sub_iff_add_le, ← log_mul (by positivity) (div_pos hN hb).ne']
  apply log_le_log (by positivity)
  rw [le_div_iff₀ hb', multi_drop b i j hj, hm]
  change _ * (multi b * (K.descFactorial j : ℝ) / ((r*K).descFactorial j : ℝ)) ≤ P
  apply le_trans _ hP
  exact le_of_eq (by field_simp)

end MR

/-! ## Equivalence with the finite exact-clique definition in Section 1 -/
namespace MR
open Finset

def FiniteForces (r k n : ℕ) : Prop :=
  ∀ χ : Fin n → Fin n → Fin r, (∀ x y, χ x y = χ y x) →
    ∃ (i : Fin r) (Q : Finset (Fin n)), Q.card = k ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i

/-- Equivalence in both directions, including minimality. -/
theorem forces_iff_finite {r k n : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    Forces r k n ↔ FiniteForces r k n := by
  constructor
  · intro hf χ hs
    let i₀ : Fin r := ⟨0, by omega⟩
    let ψ : ℕ → ℕ → Fin r := fun x y =>
      if hx : x < n then if hy : y < n then χ ⟨x,hx⟩ ⟨y,hy⟩ else i₀ else i₀
    have hψ : SymmetricColour ψ := by
      intro x y
      by_cases hx : x < n <;> by_cases hy : y < n <;> simp [ψ, hx, hy, hs]
    have he (x y : Fin n) : ψ x y = χ x y := by simp [ψ]
    by_contra hno
    apply hf ψ hψ
    intro i Q hQ hm
    change Q.card ≤ k - 1
    by_contra hcard
    obtain ⟨S, hS, hSk⟩ := exists_subset_card_eq (show k ≤ Q.card by omega)
    have hsn : ∀ x ∈ S, x < n := fun _ hx => mem_range.mp (hQ (hS hx))
    apply hno
    refine ⟨i, S.attachFin hsn, (card_attachFin S hsn).trans hSk, ?_⟩
    intro x hx y hy hxy
    rw [← he]
    exact hm _ (hS ((mem_attachFin hsn).mp hx)) _ (hS ((mem_attachFin hsn).mp hy))
      (fun h => hxy (Fin.ext h))
  · intro hf χ hs ha
    obtain ⟨i,Q,hcard,hmono⟩ := hf (fun x y => χ x y) (fun x y => hs _ _)
    let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hQ : Q.map e ⊆ range n := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact mem_range.mpr y.isLt
    have hm : Mono χ i (Q.map e) := by
      intro x hx y hy hxy
      obtain ⟨a,ha',rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb',rfl⟩ := mem_map.mp hy
      exact hmono a ha' b hb' (fun h => hxy (congrArg e h))
    have hc : (Q.map e).card ≤ k - 1 := ha i _ hQ hm
    rw [card_map, hcard] at hc
    omega

theorem ramsey_finite_spec {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    IsLeast {n : ℕ | FiniteForces r k n} (ramsey r k) := by
  have he : {n : ℕ | FiniteForces r k n} = {n : ℕ | Forces r k n} :=
    Set.ext fun _ => (forces_iff_finite hr hk).symm
  rw [he]
  exact ramsey_spec r k hr

end MR

/-! # Maximum -/
section
/-! The finite maximisation argument in Section 4. The height field is the
scaled page height fᵢ(Hᵢ), with the constant value 1 for a terminal colour.
A terminal kernel is identically zero. -/
noncomputable section
namespace MR.Maximum
open Finset

abbrev Spines (r : ℕ) := Fin r → Finset ℕ

structure Data (r : ℕ) where
  χ : ℕ → ℕ → Fin r
  X₀ : Finset ℕ
  t : Fin r → ℕ
  T : ℝ
  F : Fin r → Finset ℕ → Finset ℕ → ℝ
  Z : Spines r → Finset ℕ → Fin r → ℕ → ℕ → ℝ

variable {r : ℕ} (d : Data r)

/-- All cliques and the common pool are drawn from the same initial set. -/
structure Feasible (Q : Spines r) (X : Finset ℕ) : Prop where
  nonempty : X.Nonempty
  subset : X ⊆ d.X₀
  pages : ∀ i, Pages d.χ d.X₀ i (Q i) X
  separate : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)
  room : ∀ i, (Q i).card < d.t i
  height : ∀ i, 1 - 2 * ((Q i).card : ℝ) / (3 * d.t i) ≤ d.F i (Q i) X

def weight (i : Fin r) : ℝ := 8 * d.T * d.t i

def term (i : Fin r) (A X : Finset ℕ) : ℝ :=
  8 * d.T * A.card + weight d i * (d.F i A X - 1)

def potential (Q : Spines r) (X : Finset ℕ) : ℝ :=
  Real.log X.card + ∑ i, term d i (Q i) X

def Maximizes (Q : Spines r) (X : Finset ℕ) : Prop :=
  ∀ R Y, Feasible d R Y → potential d R Y ≤ potential d Q X

/-- The full restriction inequality on each common subset of candidates. -/
def Stable (Q : Spines r) (X : Finset ℕ) : Prop :=
  ∀ S ⊆ X, S.Nonempty →
    ∑ i, weight d i * (d.F i (Q i) S - d.F i (Q i) X) ≤
      Real.log ((X.card : ℝ) / S.card)

def Unfinished (Q : Spines r) : Prop := ∀ i, (Q i).card + 1 < d.t i

def Good (Q : Spines r) (X : Finset ℕ) (x y : ℕ) : Prop :=
  ∀ i, -1 < d.Z Q X i x y

def partners (Q : Spines r) (X : Finset ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact X.filter (Good d Q X x)

/-- Number of admissible ordered pairs, allowing the diagonal. -/
def ManyPairs (Q : Spines r) (X : Finset ℕ) : Prop :=
  Real.exp (-d.T) * (X.card : ℝ)^2 ≤ ∑ x ∈ X, ((partners d Q X x).card : ℝ)

/-- Numerical and page estimates used before choosing an extension. -/
structure Bounds : Prop where
  symm : SymmetricColour d.χ
  colours : 0 < r
  positive : 0 < d.T
  cost : 2 * (r : ℝ) ≤ Real.exp d.T
  lengths : ∀ i, 0 < d.t i
  start : d.X₀.Nonempty
  budget : Real.log (2 * Real.exp d.T) + 16 * d.T * (∑ i, (d.t i : ℝ)) ≤
    Real.log d.X₀.card
  initial : ∀ i, 1 ≤ d.F i ∅ d.X₀
  cap : ∀ Q X, Feasible d Q X → ∀ i, d.F i (Q i) X ≤ 2
  restrict : ∀ Q X, Feasible d Q X → ∀ S ⊆ X, S.Nonempty →
    ∀ i, d.F i (Q i) X ≤ d.F i (Q i) S

/-- The two local estimates used at an unfinished tuple. -/
structure LocalEstimates : Prop where
  select : ∀ Q X, Feasible d Q X → Unfinished d Q → Stable d Q X → ManyPairs d Q X
  loss : ∀ Q X, Feasible d Q X → Unfinished d Q → ∀ i x, x ∈ X →
    ∀ S ⊆ X, S.Nonempty → (∀ y ∈ S, d.χ x y = i ∧ Good d Q X x y) →
      d.F i (Q i) X - 2 / (3 * (d.t i : ℝ)) ≤ d.F i (insert x (Q i)) S

variable {d} {Q : Spines r} {X : Finset ℕ}

theorem initial_feasible (h : Bounds d) : Feasible d (fun _ => ∅) d.X₀ := by
  refine ⟨h.start, Subset.rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [Pages, Mono]
  · intro i j _
    simp
  · simpa using h.lengths
  · simpa using h.initial

/-- The ambient product contains every feasible tuple, including all choices
of the candidate set. -/
theorem exists_maximizer (h : Bounds d) :
    ∃ Q X, Feasible d Q X ∧ Maximizes d Q X := by
  classical
  let U : Finset (Spines r × Finset ℕ) :=
    Fintype.piFinset (fun _ : Fin r => d.X₀.powerset) ×ˢ d.X₀.powerset
  let V := U.filter (fun p => Feasible d p.1 p.2)
  have hmem (R : Spines r) (Y : Finset ℕ) (hf : Feasible d R Y) : (R, Y) ∈ V :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => mem_powerset.mpr (hf.pages i).1), mem_powerset.mpr hf.subset⟩, hf⟩
  have hV : V.Nonempty := ⟨_, hmem _ _ (initial_feasible h)⟩
  obtain ⟨p, hp, hmax⟩ :=
    V.exists_max_image (fun q => potential d q.1 q.2) hV
  exact ⟨p.1, p.2, (mem_filter.mp hp).2, fun R Y hR => hmax (R,Y) (hmem R Y hR)⟩

theorem restrict_feasible (h : Bounds d) (hf : Feasible d Q X)
    {S : Finset ℕ} (hs : S ⊆ X) (hn : S.Nonempty) : Feasible d Q S := by
  refine ⟨hn, hs.trans hf.subset, ?_, hf.separate, hf.room,
    fun i => (hf.height i).trans (h.restrict Q X hf S hs hn i)⟩
  intro i
  obtain ⟨hq, hm, _, hd, hc⟩ := hf.pages i
  exact ⟨hq, hm, hs.trans hf.subset, hd.mono_right hs,
    fun x hx y hy => hc x hx y (hs hy)⟩

theorem stable_of_max (h : Bounds d) (hf : Feasible d Q X) (hm : Maximizes d Q X) :
    Stable d Q X := by
  intro S hs hn
  have hcompare := hm Q S (restrict_feasible h hf hs hn)
  have hX : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hf.nonempty
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hn
  have heq (i : Fin r) : weight d i * (d.F i (Q i) S - d.F i (Q i) X) =
      term d i (Q i) S - term d i (Q i) X := by unfold term; ring
  simp_rw [heq]
  rw [sum_sub_distrib, Real.log_div hX.ne' hS.ne']
  unfold potential at hcompare
  linarith

private theorem weight_pos (h : Bounds d) (i : Fin r) : 0 < weight d i :=
  mul_pos (mul_pos (by norm_num) h.positive) (by exact_mod_cast h.lengths i)

/-- The terms paid for completed spine vertices and for height increases
together cost at most 16 T times the sum of target lengths. -/
theorem reservoir (h : Bounds d) (hf : Feasible d Q X)
    (hm : Maximizes d Q X) : 2 * Real.exp d.T ≤ (X.card : ℝ) := by
  have h0 : Real.log d.X₀.card ≤ potential d (fun _ => ∅) d.X₀ := by
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro i _
    simpa [term] using mul_nonneg (weight_pos h i).le (sub_nonneg.mpr (h.initial i))
  have h1 := h0.trans (hm _ _ (initial_feasible h))
  have h2 : ∑ i, term d i (Q i) X ≤ 16 * d.T * ∑ i, (d.t i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hlen : ((Q i).card : ℝ) ≤ d.t i := by exact_mod_cast (hf.room i).le
    have ha := mul_le_mul_of_nonneg_left hlen
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) h.positive.le)
    have hb := mul_le_mul_of_nonneg_left (h.cap Q X hf i) (weight_pos h i).le
    unfold weight at hb
    unfold term weight
    linarith
  have hlog : Real.log (2 * Real.exp d.T) ≤ Real.log X.card := by
    unfold potential at h1
    linarith [h.budget]
  have hx : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hf.nonempty
  exact (Real.log_le_log_iff (by positivity) hx).mp hlog

/-- A pivot chosen by averaging still has enough distinct partners after
discarding its diagonal entry and keeping a single colour class. -/
theorem choose_extension (h : Bounds d) (hf : Feasible d Q X)
    (hsize : 2 * Real.exp d.T ≤ (X.card : ℝ)) (hp : ManyPairs d Q X) :
    ∃ (i : Fin r) (x : ℕ) (S : Finset ℕ), x ∈ X ∧ S ⊆ X ∧ S.Nonempty ∧ x ∉ S ∧
      (∀ y ∈ S, d.χ x y = i ∧ Good d Q X x y) ∧
      Real.log X.card - 2 * d.T ≤ Real.log S.card := by
  classical
  have hxpos : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hf.nonempty
  have havg : ∑ _x ∈ X, Real.exp (-d.T) * (X.card : ℝ) ≤
      ∑ x ∈ X, ((partners d Q X x).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    unfold ManyPairs at hp
    convert hp using 1
    ring
  obtain ⟨x, hx, hxmany⟩ := Finset.exists_le_of_sum_le hf.nonempty havg
  let A := partners d Q X x
  let D := A.erase x
  have herase : (A.card : ℝ) ≤ D.card + (1 : ℝ) := by
    have he : A.card ≤ D.card + 1 := by
      by_cases hxa : x ∈ A
      · exact (card_erase_add_one hxa).symm.le
      · simp [D, erase_eq_of_notMem hxa]
    exact_mod_cast he
  have hlarge : 2 ≤ Real.exp (-d.T) * (X.card : ℝ) := by
    calc
      2 = Real.exp (-d.T) * (2 * Real.exp d.T) := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
  have hratio : 2 * (r : ℝ) * (Real.exp (-2 * d.T) * X.card) ≤
      Real.exp (-d.T) * X.card := by
    calc
      _ ≤ Real.exp d.T * (Real.exp (-2 * d.T) * X.card) :=
        mul_le_mul_of_nonneg_right h.cost (by positivity)
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, show d.T + -2 * d.T = -d.T by ring]
  let C (i : Fin r) := D.filter (fun y => d.χ x y = i)
  have hsplit : ∑ i, (C i).card = D.card :=
    (Finset.card_eq_sum_card_fiberwise (f := d.χ x) (s := D) (t := univ)
      (fun _ _ => mem_univ _)).symm
  have hcavg : ∑ _i : Fin r, Real.exp (-2 * d.T) * (X.card : ℝ) ≤
      ∑ i, ((C i).card : ℝ) := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← Nat.cast_sum, hsplit]
    change Real.exp (-d.T) * (X.card : ℝ) ≤ (A.card : ℝ) at hxmany
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
    (show (univ : Finset (Fin r)).Nonempty from ⟨⟨0, h.colours⟩, mem_univ _⟩) hcavg
  have hci : 0 < ((C i).card : ℝ) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hxpos) hi
  have hD : C i ⊆ D := filter_subset _ _
  have hA : D ⊆ A := erase_subset _ _
  have hX : A ⊆ X := by unfold A partners; exact filter_subset _ _
  refine ⟨i, x, C i, hx, hD.trans (hA.trans hX), card_pos.mp (by exact_mod_cast hci),
    fun hxs => (mem_erase.mp (hD hxs)).1 rfl, ?_, ?_⟩
  · intro y hy
    refine ⟨(mem_filter.mp hy).2, ?_⟩
    have hyA : y ∈ A := hA (hD hy)
    unfold A partners at hyA
    exact (mem_filter.mp hyA).2
  · have hlo := Real.log_le_log (mul_pos (Real.exp_pos _) hxpos) hi
    rw [Real.log_mul (Real.exp_pos _).ne' hxpos.ne', Real.log_exp] at hlo
    linarith

private theorem mono_insert_of_pages {χ : ℕ → ℕ → Fin r}
    {W A : Finset ℕ} {i : Fin r} {x : ℕ} (hs : SymmetricColour χ)
    (hp : Pages χ W i A X) (hx : x ∈ X) : Mono χ i (insert x A) := by
  obtain ⟨_, hm, _, _, hjoint⟩ := hp
  intro y hy z hz hyz
  by_cases hyx : y = x
  · subst y
    rw [hs x z]
    exact hjoint z ((mem_insert.mp hz).resolve_left hyz.symm) x hx
  have hyq := (mem_insert.mp hy).resolve_left hyx
  by_cases hzx : z = x
  · subst z
    exact hjoint y hyq x hx
  exact hm y hyq z ((mem_insert.mp hz).resolve_left hzx) hyz

def extend (Q : Spines r) (i : Fin r) (x : ℕ) : Spines r :=
  Function.update Q i (insert x (Q i))

/-- A successful extension preserves all feasibility inequalities. In the
chosen colour the threshold drops by exactly the allowed local loss. -/
theorem extend_feasible (h : Bounds d) (hf : Feasible d Q X) (hu : Unfinished d Q)
    {i : Fin r} {x : ℕ} {S : Finset ℕ} (hx : x ∈ X) (hs : S ⊆ X)
    (hn : S.Nonempty) (hxs : x ∉ S) (hc : ∀ y ∈ S, d.χ x y = i)
    (hl : d.F i (Q i) X - 2 / (3 * (d.t i : ℝ)) ≤ d.F i (insert x (Q i)) S) :
    Feasible d (extend Q i x) S := by
  have hrest := restrict_feasible h hf hs hn
  have hnot (j : Fin r) : x ∉ Q j := disjoint_right.mp (hf.pages j).2.2.2.1 hx
  refine ⟨hn, hrest.subset, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [extend, Function.update_self]
      obtain ⟨hq, _, _, hd, hjoint⟩ := hf.pages i
      refine ⟨insert_subset (hf.subset hx) hq, ?_, hrest.subset,
        disjoint_insert_left.mpr ⟨hxs, hd.mono_right hs⟩, ?_⟩
      · exact mono_insert_of_pages h.symm (hf.pages i) hx
      · intro y hy z hz
        rcases mem_insert.mp hy with he | he
        · rw [he]
          exact hc z hz
        · exact hjoint y he z (hs hz)
    · rw [extend, Function.update_of_ne hj]
      exact hrest.pages j
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      simp only [extend, Function.update_self, Function.update_of_ne hjk.symm]
      exact disjoint_insert_left.mpr ⟨hnot k, hf.separate _ _ hjk⟩
    by_cases hk : k = i
    · subst k
      simp only [extend, Function.update_self, Function.update_of_ne hj]
      exact disjoint_insert_right.mpr ⟨hnot j, hf.separate _ _ hjk⟩
    simp only [extend, Function.update_of_ne hj, Function.update_of_ne hk]
    exact hf.separate _ _ hjk
  · intro j
    by_cases hj : j = i
    · subst j
      rw [extend, Function.update_self, card_insert_of_notMem (hnot i)]
      exact hu i
    rw [extend, Function.update_of_ne hj]
    exact hf.room j
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [extend, Function.update_self, card_insert_of_notMem (hnot i),
        Nat.cast_add, Nat.cast_one]
      apply le_trans _ hl
      rw [mul_add, mul_one, add_div]
      linarith [hf.height i]
    simp only [extend, Function.update_of_ne hj]
    exact hrest.height j

/-- The spine credit is 8T. The loss on the chosen coordinate is at most
16T/3, and the logarithmic size loss at most 2T. -/
theorem extension_gain (h : Bounds d) (hf : Feasible d Q X)
    {i : Fin r} {x : ℕ} {S : Finset ℕ} (hx : x ∈ X) (hs : S ⊆ X)
    (hn : S.Nonempty) (hsize : Real.log X.card - 2 * d.T ≤ Real.log S.card)
    (hl : d.F i (Q i) X - 2 / (3 * (d.t i : ℝ)) ≤ d.F i (insert x (Q i)) S) :
    potential d Q X + 2 * d.T / 3 ≤ potential d (extend Q i x) S := by
  have hxq : x ∉ Q i := disjoint_right.mp (hf.pages i).2.2.2.1 hx
  have hother :
      ∑ j ∈ univ.erase i, term d j (Q j) X ≤
      ∑ j ∈ univ.erase i, term d j (extend Q i x j) S := by
    apply Finset.sum_le_sum
    intro j hj
    rw [extend, Function.update_of_ne (mem_erase.mp hj).1]
    unfold term
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub (h.restrict Q X hf S hs hn j) le_rfl)
        (weight_pos h j).le)
  have hdiv : weight d i * (2 / (3 * (d.t i : ℝ))) = 16 * d.T / 3 := by
    have ht : (0 : ℝ) < d.t i := by exact_mod_cast h.lengths i
    unfold weight
    field_simp
    ring
  have hchosen :
      term d i (Q i) X + 8 * d.T - 16 * d.T / 3 ≤ term d i (extend Q i x i) S := by
    have hmul := mul_le_mul_of_nonneg_left hl (weight_pos h i).le
    rw [mul_sub, hdiv] at hmul
    simp only [term, extend, Function.update_self, card_insert_of_notMem hxq,
      Nat.cast_add, Nat.cast_one]
    linarith
  unfold potential
  rw [← Finset.add_sum_erase univ (fun j => term d j (Q j) X) (mem_univ i),
      ← Finset.add_sum_erase univ (fun j => term d j (extend Q i x j) S) (mem_univ i)]
  linarith

/-- The local pair estimate is needed only at a restriction-stable tuple.
At a maximum the resulting feasible extension is impossible. -/
theorem finished_of_max (h : Bounds d) (he : LocalEstimates d)
    (hf : Feasible d Q X) (hm : Maximizes d Q X) :
    ∃ i, (Q i).card + 1 = d.t i := by
  by_contra hnone
  have hu : Unfinished d Q := by
    intro i
    exact lt_of_le_of_ne (hf.room i) (fun hi => hnone ⟨i, hi⟩)
  have hp := he.select Q X hf hu (stable_of_max h hf hm)
  obtain ⟨i, x, S, hx, hs, hn, hxs, hc, hsize⟩ :=
    choose_extension h hf (reservoir h hf hm) hp
  have hl := he.loss Q X hf hu i x hx S hs hn hc
  have hnew := extend_feasible h hf hu hx hs hn hxs (fun y hy => (hc y hy).1) hl
  have hgain := extension_gain h hf hx hs hn hsize hl
  linarith [h.positive, hm _ _ hnew]

/-- A maximising configuration with an available last vertex. -/
theorem exists_finished (h : Bounds d) (he : LocalEstimates d) :
    ∃ Q X, Feasible d Q X ∧ Maximizes d Q X ∧ ∃ i, (Q i).card + 1 = d.t i := by
  obtain ⟨Q, X, hf, hm⟩ := exists_maximizer h
  exact ⟨Q, X, hf, hm, finished_of_max h he hf hm⟩

/-- Common pages in the original vertex set, even when the candidates
have been restricted to a much smaller set. -/
def common (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (i : Fin r) (A : Finset ℕ) :
    Finset ℕ := W.filter (fun y => y ∉ A ∧ ∀ x ∈ A, χ x y = i)

theorem common_pages {χ : ℕ → ℕ → Fin r} {W A : Finset ℕ} {i : Fin r}
    (ha : A ⊆ W) (hm : Mono χ i A) :
    Pages χ W i A (common χ W i A) := by
  exact ⟨ha, hm, filter_subset _ _,
    disjoint_right.mpr (fun _ hy => (mem_filter.mp hy).2.1),
    fun x hx _ hy => (mem_filter.mp hy).2.2 x hx⟩

/-- The one-draw interface is only used for an active colour. A positive
scaled height at the last draw must give the required number of pages
for every candidate. -/
def LastDraw (d : Data r) (W : Finset ℕ) (b : Fin r → ℕ) (target : Fin r → ℝ) : Prop :=
  ∀ i A Y, Pages d.χ d.X₀ i A Y → A.card + 1 = d.t i → d.t i ≤ b i →
    0 < d.F i A Y → ∀ x ∈ Y, target i ≤ (common d.χ W i (insert x A)).card

theorem exists_book (h : Bounds d) (he : LocalEstimates d)
    {W : Finset ℕ} {b : Fin r → ℕ} {target : Fin r → ℝ}
    (hW : d.X₀ ⊆ W) (ha : Avoid d.χ W b) (hlast : LastDraw d W b target) :
    ∃ (i : Fin r) (A P : Finset ℕ), Pages d.χ W i A P ∧
      A.card = d.t i ∧ 0 < A.card ∧ A.card ≤ b i ∧ target i ≤ P.card := by
  obtain ⟨Q, X, hf, _, i, hi⟩ := exists_finished h he
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨hq, _, _, hd, _⟩ := hf.pages i
  have hxq : x ∉ Q i := disjoint_right.mp hd hx
  have hsize : (insert x (Q i)).card = d.t i := by rw [card_insert_of_notMem hxq, hi]
  have hsub := (insert_subset (hf.subset hx) hq).trans hW
  have hmono := mono_insert_of_pages h.symm (hf.pages i) hx
  have hb := ha i _ hsub hmono
  have hact : d.t i ≤ b i := hsize ▸ hb
  have hpos : 0 < d.F i (Q i) X := by
    have ht : (0 : ℝ) < d.t i := by exact_mod_cast h.lengths i
    have hj : ((Q i).card : ℝ) < d.t i := by exact_mod_cast hf.room i
    refine lt_of_lt_of_le (sub_pos.mpr ?_) (hf.height i)
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨i, _, _, common_pages hsub hmono, hsize, hsize.symm ▸ h.lengths i,
    hb, hlast i _ _ (hf.pages i) hi hact hpos x hx⟩

/-- Sufficient numerical conditions for the budget used by the maximizer. -/
theorem budget_of_length {ρ B ℓ : ℝ}
    (hT : 0 < d.T) (hB : 0 ≤ B)
    (hL : (∑ i, (d.t i : ℝ)) ≤ 5 * ρ * B)
    (hcost : 80 * d.T * ρ ≤ 9 * ℓ / 10)
    (hprofile : B * ℓ - 23 * r * Real.log 2 ≤ Real.log d.X₀.card)
    (hlarge : Real.log (2 * Real.exp d.T) ≤ B * ℓ / 10 - 23 * r * Real.log 2) :
    Real.log (2 * Real.exp d.T) + 16 * d.T * (∑ i, (d.t i : ℝ)) ≤
      Real.log d.X₀.card := by
  linarith [mul_le_mul_of_nonneg_left hL hT.le, mul_le_mul_of_nonneg_right hcost hB]

end MR.Maximum
end
end

/-! # Page -/
section
/-! ## The minimum page count and the two comparisons

The candidate population is a nonempty finite type. A map from another
population models restriction (an inclusion is the usual case). A finite
set of pages need not have a decidable membership test supplied by the user.
The incidence matrix is real-valued, with the indicator condition only
needed for the count of neighbours. -/

noncomputable section
namespace MR.Page
open Finset Filter Topology

variable {X Y S : Type*} [Fintype X] [Fintype S]

/-- The page densities of the law μ. -/
def density (A : X → Y → ℝ) (μ : X → ℝ) (y : Y) : ℝ := ∑ x, μ x * A x y

/-- Expected page count for m independent draws, with replacement. -/
def objective (A : X → Y → ℝ) (P : Finset Y) (m : ℕ) (μ : X → ℝ) : ℝ :=
  ∑ y ∈ P, density A μ y ^ m

def laws (U : Type*) [Fintype U] : Set (U → ℝ) :=
  { μ | (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 }

theorem dirac_mem [DecidableEq X] (x : X) : Pi.single x (1:ℝ) ∈ laws X := by
  simp [laws, Pi.single_apply]
  intro y
  split <;> norm_num

theorem isCompact_laws (U : Type*) [Fintype U] : IsCompact (laws U) := by
  have hc : IsClosed (laws U) :=
    (isClosed_le (continuous_const : Continuous (fun _ : U → ℝ => (0 : U → ℝ))) continuous_id).inter
      (isClosed_eq (by fun_prop : Continuous fun μ : U → ℝ => ∑ x, μ x) continuous_const)
  apply (isCompact_Icc (a := (0 : U → ℝ)) (b := 1)).of_isClosed_subset hc
  intro μ hμ
  refine ⟨hμ.1, fun x => ?_⟩
  change μ x ≤ 1
  rw [← hμ.2]
  exact single_le_sum (fun i _ => hμ.1 i) (mem_univ x)

theorem convex_laws (U : Type*) [Fintype U] : Convex ℝ (laws U) := by
  intro μ hμ θ hθ a b ha hb hab
  constructor
  · exact fun x => add_nonneg (mul_nonneg ha (hμ.1 x)) (mul_nonneg hb (hθ.1 x))
  · simp [sum_add_distrib, ← mul_sum, hμ.2, hθ.2, hab]

structure Minimum (A : X → Y → ℝ) (P : Finset Y) (m : ℕ) where
  μ : X → ℝ
  law : μ ∈ laws X
  opt : IsMinOn (objective A P m) (laws X) μ

theorem exists_minimum [Nonempty X] (A : X → Y → ℝ) (P : Finset Y) (m : ℕ) :
    Nonempty (Minimum A P m) := by
  classical
  have hc : Continuous (objective A P m) := by
    unfold objective density
    fun_prop
  obtain ⟨μ, hμ, hmin⟩ := (isCompact_laws X).exists_isMinOn
    ⟨_, dirac_mem (Classical.arbitrary X)⟩ hc.continuousOn
  exact ⟨⟨μ, hμ, hmin⟩⟩

def minimizer [Nonempty X] (A : X → Y → ℝ) (P : Finset Y) (m : ℕ) : Minimum A P m :=
  Classical.choice (exists_minimum A P m)

def F [Nonempty X] (A : X → Y → ℝ) (P : Finset Y) (m : ℕ) : ℝ :=
  objective A P m (minimizer A P m).μ

variable {A : X → Y → ℝ} {P : Finset Y} {m : ℕ}

theorem density_nonneg (hA : ∀ x y, 0 ≤ A x y) {μ : X → ℝ}
    (hμ : μ ∈ laws X) (y : Y) : 0 ≤ density A μ y :=
  sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hA x y)

theorem objective_dirac [DecidableEq X] (x : X) :
    objective A P m (Pi.single x 1) = ∑ y ∈ P, A x y ^ m := by
  simp [objective, density, Pi.single_apply]

theorem Minimum.value [Nonempty X] (u : Minimum A P m) :
    objective A P m u.μ = F A P m :=
  le_antisymm (u.opt (minimizer A P m).law) ((minimizer A P m).opt u.law)

theorem F_le [Nonempty X] {μ : X → ℝ} (hμ : μ ∈ laws X) :
    F A P m ≤ objective A P m μ :=
  (minimizer A P m).opt hμ

theorem F_le_dirac [Nonempty X] (x : X) :
    F A P m ≤ ∑ y ∈ P, A x y ^ m := by
  classical
  rw [← objective_dirac]
  exact F_le (dirac_mem x)

theorem F_le_card [Nonempty X] (hA : ∀ x y, A x y ∈ Set.Icc (0:ℝ) 1) :
    F A P m ≤ P.card := by
  refine (F_le_dirac (Classical.arbitrary X)).trans ?_
  simpa using sum_le_sum (s := P) (fun y _ =>
    pow_le_one₀ (hA (Classical.arbitrary X) y).1 (hA (Classical.arbitrary X) y).2 (n := m))

theorem density_mix [DecidableEq X] (A : X → Y → ℝ) (μ : X → ℝ)
    (x : X) (y : Y) (t : ℝ) :
    density A ((1-t) • μ + t • Pi.single x 1) y =
      density A μ y + t * (A x y - density A μ y) := by
  simp only [density, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp [Pi.single_apply]
  ring

/-- The one-sided derivative at a minimum vanishes or points uphill,
including directions towards candidates that have zero mass. -/
theorem Minimum.first_variation (u : Minimum A P m) (hm : 0 < m) (x : X) :
    0 ≤ ∑ y ∈ P, density A u.μ y ^ (m-1) * (A x y - density A u.μ y) := by
  classical
  let D := density A u.μ
  let g (t : ℝ) := ∑ y ∈ P, (D y + t * (A x y - D y)) ^ m
  have hg : HasDerivAt g (∑ y ∈ P, (m : ℝ) * D y ^ (m - 1) * (A x y - D y)) 0 := by
    unfold g
    refine HasDerivAt.fun_sum fun y _ => ?_
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (A x y - D y)).const_add
      (D y)).fun_pow m
  have hmin : ∀ t ∈ Set.Ioc (0 : ℝ) 1, g 0 ≤ g t := by
    intro t ht
    have hμ := convex_laws X u.law (dirac_mem x)
      (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have hle : objective A P m u.μ ≤
        objective A P m ((1-t) • u.μ + t • Pi.single x 1) := u.opt hμ
    simpa [g, D, objective, density_mix] using hle
  have hder : 0 ≤ ∑ y ∈ P, (m : ℝ) * D y ^ (m - 1) * (A x y - D y) := by
    apply ge_of_tendsto hg.tendsto_slope_zero_right
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin t ht))
  simp only [mul_assoc, ← mul_sum] at hder
  exact nonneg_of_mul_nonneg_right hder (by positivity : (0:ℝ) < m)

/-- Pushing a law along an arbitrary map of candidate types proves monotonicity. -/
theorem restrict_mono [Nonempty X] [Nonempty S] (ι : S → X) :
    F A P m ≤ F (A ∘ ι) P m := by
  classical
  let u := minimizer (A ∘ ι) P m
  let μ := fun x => ∑ s : S with ι s = x, u.μ s
  have hlaw : μ ∈ laws X := by
    exact ⟨fun _ => sum_nonneg fun i _ => u.law.1 i,
      (sum_fiberwise univ ι u.μ).trans u.law.2⟩
  apply (F_le hlaw).trans
  change objective A P m μ ≤ objective (A ∘ ι) P m u.μ
  apply le_of_eq
  refine sum_congr rfl fun y _ => congrArg (· ^ m) ?_
  unfold density μ
  rw [← sum_fiberwise univ ι (fun s => u.μ s * (A ∘ ι) s y)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s hs => by rw [Function.comp_apply, (mem_filter.mp hs).2]

/-- Jensen for a finite law, including zero weights and exponent zero. -/
theorem pow_expectation (P : Finset Y) {w g : Y → ℝ} (hw : ∀ y ∈ P, 0 ≤ w y)
    (h1 : ∑ y ∈ P, w y = 1) (hg : ∀ y ∈ P, 0 ≤ g y) (n : ℕ) :
    (∑ y ∈ P, w y * g y) ^ n ≤ ∑ y ∈ P, w y * g y ^ n := by
  simpa only [smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) n).map_sum_le (p := g) hw h1 hg

/-- Initialisation through the lower bounds on the row sums. -/
theorem F_lower [Nonempty X] (hP : P.Nonempty) (hA : ∀ x y, 0 ≤ A x y)
    {p : ℝ} (hp : 0 ≤ p) (hd : ∀ x, P.card * p ≤ ∑ y ∈ P, A x y) :
    P.card * p ^ m ≤ F A P m := by
  let u := minimizer A P m
  have hcard : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hP
  have h1 : ∑ _y ∈ P, (P.card : ℝ)⁻¹ = 1 := by simp [hcard.ne']
  have hsum : P.card * p ≤ ∑ y ∈ P, density A u.μ y := by
    calc
      _ = ∑ x, u.μ x * (P.card * p) := by rw [← sum_mul, u.law.2, one_mul]
      _ ≤ ∑ x, u.μ x * ∑ y ∈ P, A x y :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hd x) (u.law.1 x)
      _ = _ := by simp only [mul_sum, density]; rw [sum_comm]
  have hj := pow_expectation P (fun _ _ => (inv_pos.mpr hcard).le) h1
    (fun y _ => density_nonneg hA u.law y) m
  rw [← mul_sum, ← mul_sum] at hj
  rw [← u.value, mul_comm, ← le_div_iff₀ hcard, div_eq_inv_mul]
  exact (pow_le_pow_left₀ hp ((le_inv_mul_iff₀ hcard).mpr hsum) m).trans hj

def Indicator (A : X → Y → ℝ) : Prop := ∀ x y, A x y = 0 ∨ A x y = 1

omit [Fintype X] in
theorem Indicator.nonneg (ha : Indicator A) (x : X) (y : Y) : 0 ≤ A x y := by
  rcases ha x y with h|h <;> simp [h]

open scoped Classical in
def neighbors (A : X → Y → ℝ) (P : Finset Y) (x : X) := P.filter fun y => A x y = 1

omit [Fintype X] in
theorem neighbor_sum (ha : Indicator A) (P : Finset Y) (x : X) (g : Y → ℝ) :
    ∑ y ∈ neighbors A P x, g y = ∑ y ∈ P, A x y * g y := by
  classical
  unfold neighbors
  rw [sum_filter]
  refine sum_congr rfl fun y _ => ?_
  rcases ha x y with h|h <;> simp [h]

/-- At one remaining draw the minimum is attained by a single candidate. -/
theorem F_one [Nonempty X] (ha : Indicator A) (P : Finset Y) :
    ∃ x, F A P 1 = (neighbors A P x).card ∧
      ∀ v, (neighbors A P x).card ≤ (neighbors A P v).card := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun v => (neighbors A P v).card)
    univ_nonempty
  have hdeg (v : X) : (↑(neighbors A P v).card : ℝ) = ∑ y ∈ P, A v y := by
    simpa using neighbor_sum ha P v (fun _ => 1)
  refine ⟨x, le_antisymm ?_ ?_, fun v => hx v (mem_univ v)⟩
  · simpa [hdeg] using F_le_dirac (A := A) (P := P) (m := 1) x
  let u := minimizer A P 1
  calc
    _ = ∑ v, u.μ v * (neighbors A P x).card := by rw [← sum_mul, u.law.2, one_mul]
    _ ≤ ∑ v, u.μ v * (neighbors A P v).card :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast hx v (mem_univ v)) (u.law.1 v)
    _ = objective A P 1 u.μ := by simp only [hdeg, mul_sum, objective, density, pow_one]; rw [sum_comm]
    _ = _ := u.value

namespace Minimum
variable [Nonempty X] (u : Minimum A P m)

/-- The change of measure, with zero-density pages receiving weight zero. -/
def ν (y : Y) := density A u.μ y ^ m / F A P m
def B (x : X) (y : Y) := A x y / density A u.μ y
def d (x : X) := ∑ y ∈ P, u.ν y * u.B x y
def C (x : X) (y : Y) := u.B x y / u.d x

theorem ν_nonneg (ha : Indicator A) (hF : 0 < F A P m) (y : Y) : 0 ≤ u.ν y :=
  div_nonneg (pow_nonneg (density_nonneg ha.nonneg u.law y) m) hF.le

theorem ν_sum (hF : 0 < F A P m) : ∑ y ∈ P, u.ν y = 1 := by
  unfold ν
  rw [← sum_div]
  exact (div_eq_one_iff_eq hF.ne').mpr u.value

theorem weight_cancel (hF : 0 < F A P m) (y : Y) :
    F A P m * u.ν y = density A u.μ y ^ m := by
  unfold ν
  field_simp

theorem d_ge_one (hm : 2 ≤ m) (hF : 0 < F A P m) (x : X) : 1 ≤ u.d x := by
  have he (y : Y) : F A P m * (u.ν y * u.B x y) = density A u.μ y ^ (m-1) * A x y := by
    rw [← mul_assoc, u.weight_cancel hF, B]
    by_cases h : density A u.μ y = 0
    · simp [h, zero_pow (show m ≠ 0 by omega), zero_pow (show m-1 ≠ 0 by omega)]
    · conv_lhs => lhs; rw [show density A u.μ y ^ m = density A u.μ y ^ (m-1) * density A u.μ y by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)]]
      field_simp
  have h := u.first_variation (by omega) x
  have he' (y : Y) : density A u.μ y ^ (m-1) * density A u.μ y = density A u.μ y ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)]
  simp only [mul_sub, he', sum_sub_distrib] at h
  rw [← mul_le_mul_iff_right₀ hF, mul_one, d, mul_sum]
  simp_rw [he]
  exact u.value.ge.trans (sub_nonneg.mp h)

theorem c_sum (hm : 2 ≤ m) (hF : 0 < F A P m) (x : X) :
    ∑ y ∈ P, u.ν y * u.C x y = 1 := by
  simp only [C, ← mul_div_assoc, ← sum_div]
  exact div_self (show 0 < u.d x from lt_of_lt_of_le one_pos (u.d_ge_one hm hF x)).ne'

theorem c_nonneg (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m) (x : X) (y : Y) :
    0 ≤ u.C x y :=
  div_nonneg (div_nonneg (ha.nonneg x y) (density_nonneg ha.nonneg u.law y))
    (zero_le_one.trans (u.d_ge_one hm hF x))

theorem dc_le (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m) (x : X) (y : Y) :
    density A u.μ y * u.C x y ≤ A x y := by
  have hD := density_nonneg ha.nonneg u.law y
  have hB : 0 ≤ u.B x y := div_nonneg (ha.nonneg x y) hD
  refine (mul_le_mul_of_nonneg_left (div_le_self hB (u.d_ge_one hm hF x)) hD).trans ?_
  rcases hD.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact ha.nonneg x y
  · unfold B
    exact (mul_div_cancel₀ _ h.ne').le

theorem high_moment (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m) (x : X) :
    F A P m * ∑ y ∈ P, u.ν y * u.C x y ^ m ≤ (neighbors A P x).card := by
  have he : (↑(neighbors A P x).card : ℝ) = ∑ y ∈ P, A x y := by
    simpa using neighbor_sum ha P x (fun _ => 1)
  rw [he, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc, u.weight_cancel hF, ← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (density_nonneg ha.nonneg u.law y)
    (u.c_nonneg ha hm hF x y)) (u.dc_le ha hm hF x y) m).trans ?_
  rcases ha x y with h|h <;> simp [h, zero_pow (show m ≠ 0 by omega)]

end Minimum

namespace Minimum
variable [Nonempty X] (u : Minimum A P m)

/-- The centered Gram kernel. -/
def Z (α : ℝ) (x v : X) :=
  ((∑ y ∈ P, u.ν y * u.C x y * u.C v y) - 1) / α

theorem centered (hm : 2 ≤ m) (hF : 0 < F A P m) (α : ℝ) (x v : X) :
    u.Z α x v = (∑ y ∈ P, u.ν y * (u.C x y - 1) * (u.C v y - 1)) / α := by
  unfold Z
  have he (y : Y) : u.ν y * (u.C x y - 1) * (u.C v y - 1) =
      u.ν y * u.C x y * u.C v y - u.ν y * u.C x y - u.ν y * u.C v y + u.ν y := by ring
  simp_rw [he, sum_add_distrib, sum_sub_distrib, u.c_sum hm hF, u.ν_sum hF]
  ring

/-- The mixed page function associated with a new sampling law. -/
def G (ι : S → X) (θ : S → ℝ) := density (u.C ∘ ι) θ

theorem G_nonneg (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    (ι : S → X) {θ : S → ℝ} (hl : θ ∈ laws S) (y : Y) :
    0 ≤ u.G ι θ y :=
  density_nonneg (fun s => u.c_nonneg ha hm hF (ι s)) hl y

theorem G_density (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    (ι : S → X) {θ : S → ℝ} (hl : θ ∈ laws S) (y : Y) :
    density A u.μ y * u.G ι θ y ≤ density (A ∘ ι) θ y := by
  unfold G density
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u.dc_le ha hm hF (ι s) y) (hl.1 s)

/-- The first comparison holds before minimising, for every new law. -/
theorem restriction_comparison (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    (ι : S → X) {θ : S → ℝ} (hl : θ ∈ laws S) :
    F A P m * ∑ y ∈ P, u.ν y * u.G ι θ y ^ m ≤ objective (A ∘ ι) P m θ := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc, u.weight_cancel hF, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (density_nonneg ha.nonneg u.law y)
    (u.G_nonneg ha hm hF ι hl y)) (u.G_density ha hm hF ι hl y) m

/-- Extension changes both the page set and the exponent. -/
theorem extension_comparison (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    (x : X) (ι : S → X) {θ : S → ℝ} (hl : θ ∈ laws S) :
    F A P m * ∑ y ∈ P, u.ν y * u.C x y * u.G ι θ y ^ (m-1)
      ≤ objective (A ∘ ι) (neighbors A P x) (m-1) θ := by
  unfold objective
  rw [mul_sum, neighbor_sum ha]
  refine sum_le_sum fun y _ => ?_
  have hd := density_nonneg ha.nonneg u.law y
  rw [← mul_assoc, ← mul_assoc, u.weight_cancel hF]
  calc
    _ = (density A u.μ y * u.C x y) * (density A u.μ y * u.G ι θ y) ^ (m-1) := by
      rw [mul_pow]
      conv_lhs => lhs; lhs; rw [show density A u.μ y ^ m = density A u.μ y ^ (m-1) * density A u.μ y by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m by omega)]]
      ring
    _ ≤ _ := mul_le_mul (u.dc_le ha hm hF x y)
      (pow_le_pow_left₀ (mul_nonneg hd (u.G_nonneg ha hm hF ι hl y))
        (u.G_density ha hm hF ι hl y) _)
      (pow_nonneg (mul_nonneg hd (u.G_nonneg ha hm hF ι hl y)) _) (ha.nonneg x y)

/-- A common correlation bound passes to every new law. -/
theorem correlation_lower {α z : ℝ} (hα : 0 < α) (x : X) (ι : S → X)
    (hz : ∀ s, z ≤ u.Z α x (ι s)) {θ : S → ℝ} (hl : θ ∈ laws S) :
    1 + α * z ≤ ∑ y ∈ P, u.ν y * u.C x y * u.G ι θ y := by
  unfold G density
  simp only [mul_sum, Function.comp_apply]
  rw [sum_comm]
  calc
    _ = ∑ s, θ s * (1 + α * z) := by rw [← sum_mul, hl.2, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun s _ => ?_
      have h := (le_div_iff₀ hα).mp (hz s)
      rw [mul_comm z] at h
      simp_rw [mul_left_comm (u.ν _ * u.C x _) (θ s)]
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) (hl.1 s)

variable [Nonempty S]

/-- The extension bound for the minimum, with no hypotheses on the support
of the old minimizer. -/
theorem extension (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (x : X) (ι : S → X)
    (hz : ∀ s, -1 ≤ u.Z α x (ι s)) :
    F A P m * (1 - α) ^ (m-1) ≤ F (A ∘ ι) (neighbors A P x) (m-1) := by
  let v := minimizer (A ∘ ι) (neighbors A P x) (m-1)
  refine le_trans ?_ (u.extension_comparison ha hm hF x ι v.law)
  apply mul_le_mul_of_nonneg_left _ hF.le
  have hj := pow_expectation P (w := fun y => u.ν y * u.C x y)
    (g := u.G ι v.μ) (fun y _ => mul_nonneg (u.ν_nonneg ha hF y) (u.c_nonneg ha hm hF x y))
    (u.c_sum hm hF x) (fun y _ => u.G_nonneg ha hm hF ι v.law y) (m-1)
  refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hα') ?_ _) hj
  simpa [sub_eq_add_neg] using u.correlation_lower hα x ι hz v.law

end Minimum

/-- Homogeneous Jensen, in a form that is also valid at zero total mass. -/
theorem homogeneous_jensen (P : Finset Y) {w g : Y → ℝ} (hw : ∀ y ∈ P, 0 ≤ w y)
    (hg : ∀ y ∈ P, 0 ≤ g y) (n : ℕ) :
    (∑ y ∈ P, w y * g y) ^ (n+1)
      ≤ (∑ y ∈ P, w y) ^ n * ∑ y ∈ P, w y * g y ^ (n+1) := by
  rcases (sum_nonneg hw).eq_or_lt with h|h
  · have hz := (sum_eq_zero_iff_of_nonneg hw).mp h.symm
    have hz' (f : Y → ℝ) : ∑ y ∈ P, w y * f y = 0 :=
      sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]
    rw [hz' g, hz' (fun y => g y ^ (n+1)), mul_zero, zero_pow (by omega)]
  have hj := (convexOn_pow (𝕜 := ℝ) (n+1)).map_centerMass_le (p := g) hw h hg
  simp only [centerMass, smul_eq_mul, Function.comp_apply, ← div_eq_inv_mul, div_pow] at hj
  rw [div_le_div_iff₀ (by positivity) h, pow_succ (∑ y ∈ P, w y), ← mul_assoc,
    mul_le_mul_iff_left₀ h, mul_comm _ ((∑ y ∈ P, w y) ^ n)] at hj
  exact hj

/-- An integer-power version of the required Hölder and moment interpolation
estimate. We change measure once more, tilting by the (m-1)st root of C.
Jensen applied twice gives the sharp factor M in the powered inequality. -/
theorem mixed_moment_bound (P : Finset Y) {ν C g : Y → ℝ} {M : ℝ} (hm : 2 ≤ m)
    (hν : ∀ y, 0 ≤ ν y) (hC : ∀ y, 0 ≤ C y) (hg : ∀ y, 0 ≤ g y)
    (h1 : ∑ y ∈ P, ν y * C y = 1) (hM : 0 ≤ M)
    (hb : ∑ y ∈ P, ν y * C y ^ m ≤ M ^ (m-1)) :
    (∑ y ∈ P, ν y * C y * g y) ^ m ≤ M * ∑ y ∈ P, ν y * g y ^ m := by
  let n := m - 1
  have hn : n ≠ 0 := by unfold n; omega
  have he : n+1 = m := Nat.sub_add_cancel (by omega)
  let t (y : Y) := C y ^ (n : ℝ)⁻¹
  have ht (y : Y) : 0 ≤ t y := Real.rpow_nonneg (hC y) _
  have ht' (y : Y) : t y ^ n = C y := Real.rpow_inv_natCast_pow (hC y) hn
  let w (y : Y) := ν y * C y * t y
  have hw (y : Y) : 0 ≤ w y := mul_nonneg (mul_nonneg (hν y) (hC y)) (ht y)
  have htotal : (∑ y ∈ P, w y) ^ n ≤ M := by
    apply le_of_pow_le_pow_left₀ hn hM
    rw [← pow_mul]
    have hj := pow_expectation P (w := fun y => ν y * C y) (g := t)
      (fun y _ => mul_nonneg (hν y) (hC y)) h1 (fun y _ => ht y) (n*n)
    refine hj.trans (le_trans (le_of_eq ?_) hb)
    refine sum_congr rfl fun y _ => ?_
    rw [pow_mul, ht', ← he, pow_succ]
    ring
  have hj := homogeneous_jensen P (w := w) (g := fun y => g y / t y)
    (fun y _ => hw y) (fun y _ => div_nonneg (hg y) (ht y)) n
  rw [he] at hj
  have hzero (y : Y) (hz : t y = 0) : C y = 0 := by
    rw [← ht', hz, zero_pow hn]
  have hmean (y : Y) : w y * (g y / t y) = ν y * C y * g y := by
    unfold w
    by_cases hz : t y = 0
    · simp [hzero y hz]
    · field_simp
  simp_rw [hmean] at hj
  refine hj.trans (mul_le_mul htotal ?_
    (sum_nonneg fun y _ => mul_nonneg (hw y)
      (pow_nonneg (div_nonneg (hg y) (ht y)) _)) hM)
  refine sum_le_sum fun y _ => ?_
  unfold w
  by_cases hz : t y = 0
  · rw [hz, mul_zero, zero_mul]
    exact mul_nonneg (hν y) (pow_nonneg (hg y) m)
  · rw [div_pow, show t y ^ m = C y * t y by rw [← he, pow_succ, ht']]
    have hc : C y ≠ 0 := by rw [← ht']; exact pow_ne_zero _ hz
    exact le_of_eq (by field_simp)

namespace Minimum
variable [Nonempty X] [Nonempty S] (u : Minimum A P m)

/-- Restriction gain. The only upper bound required is the number of pages
left after adjoining x, as a multiple of the old minimum. -/
theorem restriction (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    {α z M : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (x : X) (ι : S → X) (hZ : ∀ s, z ≤ u.Z α x (ι s))
    (hcount : (neighbors A P x).card ≤ F A P m * M ^ (m-1)) :
    F A P m * (1 + α * z) ^ m ≤ M * F (A ∘ ι) P m := by
  let v := minimizer (A ∘ ι) P m
  have hb := (mul_le_mul_iff_right₀ hF).mp ((u.high_moment ha hm hF x).trans hcount)
  have hj := mixed_moment_bound P hm (u.ν_nonneg ha hF) (u.c_nonneg ha hm hF x)
    (u.G_nonneg ha hm hF ι v.law) (u.c_sum hm hF x) hM hb
  have h := (pow_le_pow_left₀ (by positivity) (u.correlation_lower hα x ι hZ v.law) m).trans hj
  refine (mul_le_mul_of_nonneg_left h hF.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u.restriction_comparison ha hm hF ι v.law) hM

end Minimum

/-- Both moves use the same positive reference count, N p^t exp(-a). -/
def height (q f : ℝ) := Real.log (f / q)

namespace Minimum
variable [Nonempty X] [Nonempty S] (u : Minimum A P m)

theorem height_extension (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    {q α : ℝ} (hq : 0 < q) (hα : 0 < α) (hα' : α < 1)
    (x : X) (ι : S → X) (hz : ∀ s, -1 ≤ u.Z α x (ι s)) :
    height q (F A P m) + ↑(m-1) * Real.log (1 - α) ≤
      height q (F (A ∘ ι) (neighbors A P x) (m-1)) := by
  have h := u.extension ha hm hF hα hα'.le x ι hz
  have h1 := sub_pos.mpr hα'
  have hp := mul_pos hF (pow_pos h1 (m-1))
  have hl := Real.log_le_log hp h
  rw [Real.log_mul hF.ne' (pow_pos h1 (m-1)).ne', Real.log_pow] at hl
  unfold height
  rw [Real.log_div hF.ne' hq.ne', Real.log_div (hp.trans_le h).ne' hq.ne']
  linarith

theorem height_restriction (ha : Indicator A) (hm : 2 ≤ m) (hF : 0 < F A P m)
    {q α z M : ℝ} (hq : 0 < q) (hα : 0 < α) (hz : 0 ≤ z) (hM : 0 < M)
    (x : X) (ι : S → X) (hZ : ∀ s, z ≤ u.Z α x (ι s))
    (hcount : (neighbors A P x).card ≤ F A P m * M ^ (m-1)) :
    m * Real.log (1 + α * z) - Real.log M ≤
      height q (F (A ∘ ι) P m) - height q (F A P m) := by
  have h := u.restriction ha hm hF hα hz hM.le x ι hZ hcount
  have hp : 0 < (1 + α * z) ^ m := by positivity
  have hf : 0 < F (A ∘ ι) P m := hF.trans_le (restrict_mono ι)
  have hl := Real.log_le_log (mul_pos hF hp) h
  rw [Real.log_mul hF.ne' hp.ne', Real.log_pow, Real.log_mul hM.ne' hf.ne'] at hl
  unfold height
  rw [Real.log_div hf.ne' hq.ne', Real.log_div hF.ne' hq.ne']
  linarith

end Minimum

end MR.Page
end
end

/-! # LastDraw -/
section
/-! Link the finite height comparison to actual common-neighbour counts. -/
noncomputable section
namespace MR.Maximum

open Finset

variable {r : ℕ}

def incidence (χ : ℕ → ℕ → Fin r) (i : Fin r) (X : Finset ℕ) (x : X) (y : ℕ) : ℝ :=
  if y ≠ (x : ℕ) ∧ χ x y = i then 1 else 0

theorem incidence_indicator (χ : ℕ → ℕ → Fin r) (i : Fin r) (X : Finset ℕ) :
    Page.Indicator (incidence χ i X) := by
  intro x y
  unfold incidence
  split <;> simp

theorem neighbors_eq_common (χ : ℕ → ℕ → Fin r) (i : Fin r)
    (W A X : Finset ℕ) (x : X) :
    Page.neighbors (incidence χ i X) (common χ W i A) x =
      common χ W i (insert (x : ℕ) A) := by
  classical
  ext y
  simp [Page.neighbors, incidence, common]
  tauto

theorem common_empty (χ : ℕ → ℕ → Fin r) (i : Fin r) (W : Finset ℕ) :
    common χ W i ∅ = W := by
  ext
  simp [common]

/-- The minimum is evaluated on the candidate subtype, with pages in W.
The arbitrary empty-set value is never used by a feasible configuration. -/
def pageCount (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (i : Fin r) (A X : Finset ℕ)
    (m : ℕ) : ℝ :=
  if hn : X.Nonempty then
    letI : Nonempty X := hn.to_subtype
    Page.F (incidence χ i X) (common χ W i A) m
  else 0

theorem pageCount_eq {χ : ℕ → ℕ → Fin r} {W A X : Finset ℕ} {i : Fin r}
    {m : ℕ} [Nonempty X] :
    pageCount χ W i A X m = Page.F (incidence χ i X) (common χ W i A) m := by
  have hn : X.Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  simp [pageCount, hn]

variable {χ : ℕ → ℕ → Fin r} {W A X S : Finset ℕ} {i : Fin r} {m : ℕ}

theorem pageCount_nonneg (hx : X.Nonempty) : 0 ≤ pageCount χ W i A X m := by
  let _ := hx.to_subtype
  rw [pageCount_eq]
  let u := Page.minimizer (incidence χ i X) (common χ W i A) m
  exact Finset.sum_nonneg fun y _ => pow_nonneg
    (Page.density_nonneg (incidence_indicator χ i X).nonneg u.law y) m

theorem pageCount_upper (hx : X.Nonempty) :
    pageCount χ W i A X m ≤ (common χ W i A).card := by
  let _ := hx.to_subtype
  rw [pageCount_eq]
  apply Page.F_le_card
  intro x y
  rcases incidence_indicator χ i X x y with hz | hz <;> simp [hz]

theorem pageCount_mono (hs : S ⊆ X) (hn : S.Nonempty) :
    pageCount χ W i A X m ≤ pageCount χ W i A S m := by
  let _ := hn.to_subtype
  let _ := (hn.mono hs).to_subtype
  rw [pageCount_eq, pageCount_eq]
  exact Page.restrict_mono (A := incidence χ i X) (fun y : S => ⟨y, hs y.property⟩)

theorem pageCount_one (x : X) :
    pageCount χ W i A X 1 ≤ (common χ W i (insert (x : ℕ) A)).card := by
  let _ : Nonempty X := ⟨x⟩
  rw [pageCount_eq, ← neighbors_eq_common χ i W A X x]
  obtain ⟨z, hz, hmin⟩ := Page.F_one (incidence_indicator χ i X) (common χ W i A)
  rw [hz]
  exact_mod_cast hmin x

/-- Uniform lower degree on the initial class implies the lower bound
on the expected number of pages for any number of independent draws. -/
theorem pageCount_initial (hx : X.Nonempty) (hw : W.Nonempty) {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ x ∈ X, (W.card : ℝ) * p ≤ (common χ W i {x}).card) :
    (W.card : ℝ) * p ^ m ≤ pageCount χ W i ∅ X m := by
  let _ := hx.to_subtype
  rw [pageCount_eq, common_empty]
  apply Page.F_lower hw (incidence_indicator χ i X).nonneg hp
  intro x
  have h := Page.neighbor_sum (incidence_indicator χ i X) W x (fun _ => 1)
  have hn := neighbors_eq_common χ i W ∅ X x
  rw [common_empty] at hn
  rw [hn] at h
  simpa using (hd x x.property).trans (le_of_eq (by simpa using h :
    ((common χ W i {↑x}).card : ℝ) = ∑ y ∈ W, incidence χ i X x y))

/-- Reference page counts qᵢ and monotone scales. The scale is zero at
the origin. Since Lean uses log 0 = 0, a zero minimum has scaled value
zero and cannot meet any feasibility threshold. -/
structure PageModel (d : Data r) (W : Finset ℕ) (b : Fin r → ℕ) where
  q : Fin r → ℝ
  scale : Fin r → ℝ → ℝ
  qpos : ∀ i, 0 < q i
  mono : ∀ i, Monotone (scale i)
  zero : ∀ i, scale i 0 = 0
  formula : ∀ i A X, d.F i A X = if d.t i ≤ b i then
    scale i (Page.height (q i) (pageCount d.χ W i A X (d.t i - A.card))) else 1

variable {d : Data r} {b : Fin r → ℕ} {Q : Spines r}

namespace PageModel

variable (u : PageModel d W b)

theorem feasible_pos (hf : Feasible d Q X) (i : Fin r) : 0 < d.F i (Q i) X := by
  have hj : ((Q i).card : ℝ) < d.t i := by exact_mod_cast hf.room i
  have ht : (0 : ℝ) < d.t i := lt_of_le_of_lt (by positivity) hj
  exact lt_of_lt_of_le (sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by linarith))) (hf.height i)

theorem count_exceeds (hx : X.Nonempty) (hi : d.t i ≤ b i) (hp : 0 < d.F i A X) :
    u.q i < pageCount d.χ W i A X (d.t i - A.card) := by
  rw [u.formula, ite_eq_left hi] at hp
  by_contra! hle
  have hlog := Real.log_nonpos
    (div_nonneg (pageCount_nonneg hx) (u.qpos i).le) ((div_le_one (u.qpos i)).mpr hle)
  exact hp.not_ge ((u.mono i hlog).trans_eq (u.zero i))

/-- No last-draw hypothesis remains beyond the target comparison supplied
by the falling-factorial estimate. -/
theorem last_draw {target : Fin r → ℝ} (ht : ∀ i, d.t i ≤ b i → target i ≤ u.q i) :
    LastDraw d W b target := by
  intro i A Y _ hlen hi hpos x hx
  have hc := u.count_exceeds ⟨x, hx⟩ hi hpos
  rw [show d.t i - A.card = 1 by omega] at hc
  exact (ht i hi).trans (hc.le.trans (pageCount_one ⟨x, hx⟩))

theorem restrict (u : PageModel d W b) (hf : Feasible d Q X)
    (hs : S ⊆ X) (hn : S.Nonempty) (i : Fin r) :
    d.F i (Q i) X ≤ d.F i (Q i) S := by
  by_cases hi : d.t i ≤ b i
  · have hp := (u.qpos i).trans (u.count_exceeds hf.nonempty hi (feasible_pos hf i))
    rw [u.formula, u.formula, ite_eq_left hi, ite_eq_left hi]
    exact u.mono i (Real.log_le_log (div_pos hp (u.qpos i))
      (div_le_div_of_nonneg_right (pageCount_mono hs hn) (u.qpos i).le))
  · simp only [u.formula, ite_eq_right hi, le_refl]

theorem initial (hx : d.X₀.Nonempty) (hw : W.Nonempty) {p : Fin r → ℝ}
    (hp : ∀ i, d.t i ≤ b i → 0 < p i)
    (hd : ∀ i, d.t i ≤ b i → ∀ x ∈ d.X₀,
      (W.card : ℝ) * p i ≤ (common d.χ W i {x}).card)
    (hscale : ∀ i, d.t i ≤ b i →
      1 ≤ u.scale i (Page.height (u.q i) (W.card * p i ^ d.t i)))
    (i : Fin r) : 1 ≤ d.F i ∅ d.X₀ := by
  rw [u.formula]
  by_cases hi : d.t i ≤ b i
  · rw [ite_eq_left hi, card_empty, Nat.sub_zero]
    have hcard : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr hw
    have hcount := pageCount_initial (m := d.t i) hx hw (hp i hi).le (hd i hi)
    exact (hscale i hi).trans (u.mono i (Real.log_le_log
      (div_pos (mul_pos hcard (pow_pos (hp i hi) _)) (u.qpos i))
      (div_le_div_of_nonneg_right hcount (u.qpos i).le)))
  · rw [ite_eq_right hi]

/-- It suffices to cap the height of the unweighted page set. -/
theorem cap (hc : ∀ i A, d.t i ≤ b i → A ⊆ d.X₀ → Mono d.χ i A → A.card < d.t i →
      u.scale i (Page.height (u.q i) (common d.χ W i A).card) ≤ 2)
    (hf : Feasible d Q X) (i : Fin r) : d.F i (Q i) X ≤ 2 := by
  by_cases hi : d.t i ≤ b i
  · have hp := (u.qpos i).trans (u.count_exceeds hf.nonempty hi (feasible_pos hf i))
    rw [u.formula, ite_eq_left hi]
    exact (u.mono i (Real.log_le_log (div_pos hp (u.qpos i))
      (div_le_div_of_nonneg_right (pageCount_upper hf.nonempty) (u.qpos i).le))).trans
      (hc i _ hi (hf.pages i).1 (hf.pages i).2.1 (hf.room i))
  · rw [u.formula, ite_eq_right hi]
    norm_num

/-- The remaining one-dimensional scale estimate and the definition of
the kernels. The inequality here is on real arguments of the scale
only, without a new page minimum or a new candidate set. -/
def Step (u : PageModel d W b) : Prop :=
  ∀ Q X (hf : Feasible d Q X), Unfinished d Q → ∀ i, d.t i ≤ b i →
    let _ : Nonempty X := hf.nonempty.to_subtype
    let m := d.t i - (Q i).card
    let A := incidence d.χ i X
    let Y := common d.χ W i (Q i)
    let H := Page.height (u.q i) (Page.F A Y m)
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      (∀ x y : X, d.Z Q X i x y = (Page.minimizer A Y m).Z α x y) ∧
      u.scale i H - 2 / (3 * d.t i) ≤
        u.scale i (H + ↑(m-1) * Real.log (1 - α))

theorem loss (hstep : u.Step) (hf : Feasible d Q X) (hu : Unfinished d Q)
    {x : ℕ} (hx : x ∈ X) (hs : S ⊆ X) (hn : S.Nonempty)
    (hg : ∀ y ∈ S, Good d Q X x y) (i : Fin r) :
    d.F i (Q i) X - 2 / (3 * (d.t i : ℝ)) ≤ d.F i (insert x (Q i)) S := by
  by_cases hi : d.t i ≤ b i
  · let _ := hf.nonempty.to_subtype
    let _ := hn.to_subtype
    let m := d.t i - (Q i).card
    let A := incidence d.χ i X
    let Y := common d.χ W i (Q i)
    let x₀ : X := ⟨x, hx⟩
    let ι : S → X := fun y => ⟨y, hs y.property⟩
    have hm : 2 ≤ m := by unfold m; have := hu i; omega
    have hxq : x ∉ Q i := disjoint_right.mp (hf.pages i).2.2.2.1 hx
    have hm' : d.t i - (insert x (Q i)).card = m - 1 := by
      rw [card_insert_of_notMem hxq]
      unfold m
      omega
    obtain ⟨α, hα, hα', hz, hscale⟩ := hstep Q X hf hu i hi
    have hp := (u.qpos i).trans (u.count_exceeds hf.nonempty hi (feasible_pos hf i))
    rw [pageCount_eq] at hp
    have hgood : ∀ y : S, -1 ≤ (Page.minimizer A Y m).Z α x₀ (ι y) := by
      intro y
      rw [← hz]
      exact (hg y y.property i).le
    have hraw := (Page.minimizer A Y m).height_extension
      (incidence_indicator d.χ i X) hm hp (u.qpos i) hα hα' x₀ ι hgood
    change _ ≤ Page.height _ (Page.F (incidence d.χ i S)
      (Page.neighbors (incidence d.χ i X) (common d.χ W i (Q i)) x₀) (m-1)) at hraw
    rw [neighbors_eq_common] at hraw
    rw [u.formula, u.formula, ite_eq_left hi, ite_eq_left hi, hm', pageCount_eq, pageCount_eq]
    exact hscale.trans (u.mono i hraw)
  · rw [u.formula, u.formula, ite_eq_right hi, ite_eq_right hi]
    exact sub_le_self _ (by positivity)

theorem local_estimates (hstep : u.Step)
    (hsel : ∀ Q X, Feasible d Q X → Unfinished d Q → Stable d Q X → ManyPairs d Q X) :
    LocalEstimates d :=
  ⟨hsel, fun _ _ hf hu i _ hx _ hs hn hc => u.loss hstep hf hu hx hs hn
    (fun y hy => (hc y hy).2) i⟩

/-- Specialisation of the finite maximum theorem to the actual page
functional. The selection estimate on stable tuples and the scalar scale
estimate are listed explicitly. The restriction monotonicity, extension
inequality and last draw follow from the minimum over probability laws. -/
theorem book (hsymm : SymmetricColour d.χ) (hr : 0 < r)
    (hT : 0 < d.T) (hcost : 2 * (r : ℝ) ≤ Real.exp d.T) (ht : ∀ i, 0 < d.t i)
    (hx : d.X₀.Nonempty) (hsub : d.X₀ ⊆ W) (ha : Avoid d.χ W b)
    (hbudget : Real.log (2 * Real.exp d.T) + 16 * d.T * (∑ i, (d.t i : ℝ)) ≤
      Real.log d.X₀.card)
    {p target : Fin r → ℝ} (hp : ∀ i, d.t i ≤ b i → 0 < p i)
    (hd : ∀ i, d.t i ≤ b i → ∀ x ∈ d.X₀,
      (W.card : ℝ) * p i ≤ (common d.χ W i {x}).card)
    (hscale : ∀ i, d.t i ≤ b i →
      1 ≤ u.scale i (Page.height (u.q i) (W.card * p i ^ d.t i)))
    (hcap : ∀ i A, d.t i ≤ b i → A ⊆ d.X₀ → Mono d.χ i A → A.card < d.t i →
      u.scale i (Page.height (u.q i) (common d.χ W i A).card) ≤ 2)
    (hgoal : ∀ i, d.t i ≤ b i → target i ≤ u.q i)
    (hstep : u.Step)
    (hsel : ∀ Q X, Feasible d Q X → Unfinished d Q → Stable d Q X → ManyPairs d Q X) :
    ∃ (i : Fin r) (A P : Finset ℕ), Pages d.χ W i A P ∧
      A.card = d.t i ∧ 0 < A.card ∧ A.card ≤ b i ∧ target i ≤ P.card := by
  have h : Bounds d :=
    ⟨hsymm, hr, hT, hcost, ht, hx, hbudget,
      u.initial hx (hx.mono hsub) hp hd hscale,
      fun _ _ hf => u.cap hcap hf,
      fun _ _ hf _ hs hn => u.restrict hf hs hn⟩
  exact exists_book h (u.local_estimates hstep hsel) hsub ha (u.last_draw hgoal)

end PageModel

end MR.Maximum
end
end

/-! # Selection -/
section
/-!
# Finite formulation and uniform application of the selection proposition

`Statement` names a proposition, not a proof of it. The parameters are fixed
there. `AsymptoticStatement` adds the quantifiers and threshold in the paper.
The reduction to `ManyPairs` keeps the diagonal in the ordered pair count.
-/

noncomputable section
namespace MR.Selection
open Finset MR.Maximum
open scoped Classical

variable {Ω : Type} [Fintype Ω] {r K : ℕ} {lam : ℝ}

/-- Independent sampling, including equal outcomes. -/
def pairMean (w : Ω → ℝ) (f : Ω → Ω → ℝ) : ℝ :=
  ∑ x, ∑ y, w x * w y * f x y

def Law (w : Ω → ℝ) : Prop := (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1

/-- Each colour has its own finite-dimensional real feature space. -/
def Gram (Z : Fin r → Ω → Ω → ℝ) : Prop :=
  ∀ i, ∃ (n : ℕ) (V : Ω → Fin n → ℝ), ∀ x y, Z i x y = ∑ k, V x k * V y k

omit [Fintype Ω] in
/-- A finite page kernel in the form of the centring identity has a
coordinate Gram representation even when some pages have zero weight. -/
theorem page_gram {Y : Type*} (P : Finset Y) (ν : Y → ℝ) (C : Ω → Y → ℝ)
    {α : ℝ} (hα : 0 < α) (hν : ∀ y ∈ P, 0 ≤ ν y) :
    ∃ (n : ℕ) (V : Ω → Fin n → ℝ), ∀ x z,
      (∑ y ∈ P, ν y * (C x y - 1) * (C z y - 1)) / α =
        ∑ k, V x k * V z k := by
  let e := Fintype.equivFin ↥P
  let v := fun x (y : ↥P) => Real.sqrt (ν y / α) * (C x y - 1)
  refine ⟨Fintype.card ↥P, (fun x k => v x (e.symm k)), ?_⟩
  intro x z
  rw [← sum_coe_sort, sum_div]
  apply Fintype.sum_equiv e
  intro y
  simp only [Equiv.symm_apply_apply, v]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_nonneg (hν y y.property) hα.le)]
  ring

/-- Mixed moments are squared norms of tensor averages, for arbitrary
weight vectors and all lists of coordinates, including repetitions. -/
theorem mixed_nonnegative {Z : Fin r → Ω → Ω → ℝ} (hg : Gram Z)
    (w : Ω → ℝ) {I : Type*} [Fintype I] (c : I → Fin r) :
    0 ≤ pairMean w (fun x y => ∏ j, Z (c j) x y) := by
  choose n V hV using hg
  let U (x : Ω) (k : ∀ j, Fin (n (c j))) := ∏ j, V (c j) x (k j)
  have hsq : pairMean w (fun x y => ∏ j, Z (c j) x y) =
      ∑ k, (∑ x, w x * U x k)^2 := by
    simp only [pairMean, hV, Fintype.prod_sum, prod_mul_distrib, sq, sum_mul_sum]
    simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    unfold U
    ring
  rw [hsq]
  exact sum_nonneg fun _ _ => sq_nonneg _

def clipped (r : ℕ) (z : ℝ) : ℝ := min (max z 0) ((r : ℝ)^100)

def L (r : ℕ) (lam : ℝ) : ℝ := 1000 * lam^2 * (r : ℝ)^3

def cutMass (K : ℕ) : ℝ := Real.exp (-((K : ℝ)^((1 : ℝ) / 8)))

def rectangleMean (w : Ω → ℝ) (A B : Finset Ω) (f : Ω → Ω → ℝ) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B, w x * w y * f x y) / ((∑ x ∈ A, w x) * ∑ y ∈ B, w y)

/-- The moment estimate is required only for singletons and the full set.
The two sets in the rectangle estimate need not be disjoint. -/
structure Hypotheses (K : ℕ) (lam : ℝ) (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ) : Prop where
  gram : Gram Z
  marginal : ∀ i, pairMean w (fun x y =>
    Real.exp (|Z i x y| / (r : ℝ)^34)) ≤ (r : ℝ)^6
  exponential : ∀ J : Finset (Fin r), J.card = 1 ∨ J = univ →
    pairMean w (fun x y => Real.exp (2 * (lam * r) * ∑ i ∈ J, clipped r (Z i x y))) ≤
      Real.exp (L r lam * J.card / r)
  rectangle : ∀ A B : Finset Ω, cutMass K ≤ ∑ x ∈ A, w x →
    cutMass K ≤ ∑ y ∈ B, w y →
    ∀ i, -(1 / 10^5 : ℝ) ≤ rectangleMean w A B (Z i)

def success (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ) : ℝ :=
  pairMean w (fun x y => if ∀ i, -1 < Z i x y then 1 else 0)

/-- The fixed-parameter selection assertion for arbitrary finite laws. -/
def Statement (r K : ℕ) (lam : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ),
    Law w → Hypotheses K lam w Z → Real.exp (-(lam * r)) ≤ success w Z

def threshold (r : ℕ) (lam : ℝ) : ℝ :=
  Real.exp (Real.exp (Real.exp (10^8 * lam^2 * (r : ℝ)^3 * Real.log r)))

def AsymptoticStatement : Prop :=
  ∃ lam₀ : ℝ, 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam → ∃ r₀ : ℕ, 2 ≤ r₀ ∧
    ∀ r : ℕ, r₀ ≤ r → ∀ K : ℕ, threshold r lam ≤ K → Statement r K lam

def uniform (X : Finset ℕ) : ↥X → ℝ := fun _ => (X.card : ℝ)⁻¹

def restrictKernel (d : Data r) (Q : Spines r) (X : Finset ℕ) :
    Fin r → ↥X → ↥X → ℝ := fun i x y => d.Z Q X i x y

def KernelInput (d : Data r) (K : ℕ) (lam : ℝ) : Prop :=
  d.T = lam * r ∧ ∀ Q X, Feasible d Q X → Unfinished d Q → Stable d Q X →
    Hypotheses K lam (uniform X) (restrictKernel d Q X)

def Loss (d : Data r) : Prop :=
  ∀ Q X, Feasible d Q X → Unfinished d Q → ∀ i x, x ∈ X →
    ∀ S ⊆ X, S.Nonempty → (∀ y ∈ S, d.χ x y = i ∧ Good d Q X x y) →
      d.F i (Q i) X - 2 / (3 * (d.t i : ℝ)) ≤ d.F i (insert x (Q i)) S

theorem law_uniform {X : Finset ℕ} (hX : X.Nonempty) : Law (uniform X) := by
  refine ⟨fun _ => inv_nonneg.mpr (by positivity), ?_⟩
  have hx : (X.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hX)).ne'
  simp only [uniform, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hx]

theorem uniform_mean (X : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    pairMean (uniform X) (fun x y => f x y) =
    (∑ x ∈ X, ∑ y ∈ X, f x y) / (X.card : ℝ)^2 := by
  simp only [pairMean, uniform, ← mul_sum, sum_coe_sort]
  rw [div_eq_mul_inv, sq, mul_inv, mul_comm, sum_coe_sort X (fun x => ∑ y ∈ X, f x y)]

theorem uniform_success (d : Data r) (Q : Spines r) (X : Finset ℕ) :
    success (uniform X) (restrictKernel d Q X) =
      (∑ x ∈ X, ((partners d Q X x).card : ℝ)) / (X.card : ℝ)^2 := by
  have h := uniform_mean X (fun x y => if Good d Q X x y then (1 : ℝ) else 0)
  simp only [sum_boole] at h
  refine Eq.trans ?_ h
  unfold success
  congr 1
  funext x y
  unfold Good restrictKernel
  split_ifs <;> rfl

theorem manyPairs {d : Data r} {Q : Spines r} {X : Finset ℕ}
    (hs : Statement r K lam) (ht : d.T = lam * r) (hX : X.Nonempty)
    (hi : Hypotheses K lam (uniform X) (restrictKernel d Q X)) : ManyPairs d Q X := by
  have h := hs _ _ _ (law_uniform hX) hi
  have hx : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hX)
  rw [uniform_success, le_div_iff₀ (by positivity), ← ht] at h
  exact h

theorem localEstimates {d : Data r} (hs : Statement r K lam)
    (hi : KernelInput d K lam) (hl : Loss d) : LocalEstimates d :=
  ⟨fun Q X hf hu ht => manyPairs hs hi.1 hf.nonempty (hi.2 Q X hf hu ht), hl⟩

end MR.Selection
end
end

/-! # Scale -/
section
/-! ## Rescaling the height in the book argument

The two squared positive parts provide a single antiderivative on the
whole line. The quadratic remainder estimate below applies across both
breakpoints, in either direction. Only the nonnegative half-line is
needed for the height potential. -/

noncomputable section
namespace MR.Scale
open Filter Topology Finset

/-- Width of the transition between the two constant slopes. -/
def width (a W : ℝ) := a - a ^ 2 / W

def f (a W h : ℝ) :=
  h / a - (max (h-a) 0 ^ 2 - max (h-a-width a W) 0 ^ 2) / (2 * a ^ 2)

def slope (a W h : ℝ) := max (1 / W) (1 / a * (1 - max (h-a) 0 / a))

variable {a W h k : ℝ}

theorem width_bounds (ha : 0 < a) (haw : a ≤ W) : 0 ≤ width a W ∧ width a W ≤ a := by
  have hw := ha.trans_le haw
  unfold width
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hw).mpr ?_), sub_le_self _ (by positivity)⟩
  simpa [sq] using mul_le_mul_of_nonneg_left haw ha.le

theorem slope_formula (ha : 0 < a) (haw : a ≤ W) (h : ℝ) :
    slope a W h = 1 / a - (max (h-a) 0 - max (h-a-width a W) 0) / a^2 := by
  have hu := (width_bounds ha haw).1
  have he : 1 / W = 1 / a - width a W / a^2 := by
    unfold width
    have hw := ha.trans_le haw
    field_simp
    ring
  unfold slope
  rw [he, show 1 / a * (1 - max (h-a) 0 / a) = 1 / a - max (h-a) 0 / a^2 by ring]
  rcases le_total (h-a) (width a W) with hl|hr
  · rw [max_eq_right (sub_nonpos.mpr hl), sub_zero]
    exact max_eq_right (sub_le_sub_left
      (div_le_div_of_nonneg_right (max_le hl hu) (sq_nonneg a)) _)
  · rw [max_eq_left (hu.trans hr), max_eq_left (sub_nonneg.mpr hr),
      sub_sub_cancel]
    exact max_eq_left (sub_le_sub_left (div_le_div_of_nonneg_right hr (sq_nonneg a)) _)

/-- Both the sign and the exact constant in the positive-part remainder. -/
theorem hinge (x y : ℝ) :
    0 ≤ max y 0 ^ 2 - max x 0 ^ 2 - 2 * max x 0 * (y-x) ∧
    max y 0 ^ 2 - max x 0 ^ 2 - 2 * max x 0 * (y-x) ≤ (y-x)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [max_eq_left hx, max_eq_left hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]
  · rw [max_eq_left hx, max_eq_right hy]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_right hx, max_eq_left hy]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_right hx, max_eq_right hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]

/-- Uniform second-order bound about the old height in either direction. -/
theorem taylor (ha : 0 < a) (haw : a ≤ W) (h k : ℝ) :
    |f a W k - f a W h - slope a W h * (k-h)| ≤ (k-h)^2 / (2*a^2) := by
  have h₁ := hinge (h-a) (k-a)
  have h₂ := hinge (h-a-width a W) (k-a-width a W)
  rw [sub_sub_sub_cancel_right] at h₁
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h₂
  rw [slope_formula ha haw, abs_le]
  unfold f
  constructor <;> field_simp <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The derivative at the breakpoints follows from the same remainder. -/
theorem derivative (ha : 0 < a) (haw : a ≤ W) (h : ℝ) :
    HasDerivAt (f a W) (slope a W h) h := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto (fun t : ℝ => |t| / (2*a^2)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (continuousAt_id (x := (0:ℝ))).abs.tendsto.div_const (2*a^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    have hr := taylor ha haw h (h+t)
    rw [add_sub_cancel_left] at hr
    rw [Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div,
      div_sub' ht, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
    rw [mul_comm t (slope _ _ _), div_mul_eq_mul_div, ← sq, sq_abs]
    exact hr

theorem slope_lipschitz (h k : ℝ) (ha : 0 < a) (W : ℝ) :
    |slope a W k - slope a W h| ≤ |k-h| / a^2 := by
  unfold slope
  rw [max_comm (1 / W), max_comm (1 / W)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1/a * (1 - max (k-a) 0 / a) - 1/a * (1 - max (h-a) 0 / a) =
        (max (h-a) 0 - max (k-a) 0) / a^2 by ring, abs_div, abs_of_pos (sq_pos_of_pos ha)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [sub_sub_sub_cancel_right, abs_sub_comm h k] using
    abs_max_sub_max_le_abs (h-a) (k-a) 0

theorem slope_bounds (ha : 0 < a) (haw : a ≤ W) (h : ℝ) :
    1 / W ≤ slope a W h ∧ slope a W h ≤ 1 / a := by
  refine ⟨le_max_left _ _, max_le (one_div_le_one_div_of_le ha haw) ?_⟩
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (div_nonneg (le_max_right _ _) ha.le))

theorem slope_pos (ha : 0 < a) (haw : a ≤ W) (h : ℝ) : 0 < slope a W h :=
  (one_div_pos.mpr (ha.trans_le haw)).trans_le (slope_bounds ha haw h).1

theorem linear (ha : 0 < a) (haw : a ≤ W) (hh : h ≤ a) : f a W h = h / a := by
  unfold f
  rw [max_eq_right (sub_nonpos.mpr hh),
    max_eq_right (sub_nonpos.mpr ((sub_nonpos.mpr hh).trans (width_bounds ha haw).1))]
  ring

theorem zero (ha : 0 < a) (haw : a ≤ W) : f a W 0 = 0 := by
  rw [linear ha haw ha.le, zero_div]

theorem monotonicity (ha : 0 < a) (haw : a ≤ W) : Monotone (f a W) :=
  monotone_of_hasDerivAt_nonneg (derivative ha haw) fun h => (slope_pos ha haw h).le

theorem nonneg (ha : 0 < a) (haw : a ≤ W) (hh : 0 ≤ h) : 0 ≤ f a W h :=
  (zero ha haw).ge.trans (monotonicity ha haw hh)

theorem increment (ha : 0 < a) (haw : a ≤ W) (hk : h ≤ k) :
    k-h ≤ W * (f a W k - f a W h) := by
  have hw := ha.trans_le haw
  have hmono : Monotone (fun x => f a W x - x / W) :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => slope a W x - 1/W)
      (fun x => (derivative ha haw x).fun_sub ((hasDerivAt_id' x).div_const W))
      (fun x => sub_nonneg.mpr (slope_bounds ha haw x).1)
  have he : (k-h)/W ≤ f a W k - f a W h := by
    rw [sub_div]
    linarith only [show f a W h - h/W ≤ f a W k - k/W from hmono hk]
  rw [mul_comm]
  exact (div_le_iff₀ hw).mp he

/-- In applications b is 1 - 2j/(3t). -/
theorem feasible_iff (ha : 0 < a) (haw : a ≤ W) {b : ℝ} (hb : b ≤ 1) (h : ℝ) :
    b ≤ f a W h ↔ a * b ≤ h := by
  rcases le_total h a with hh|hh
  · rw [linear ha haw hh, le_div_iff₀ ha, mul_comm]
  · have h₁ : 1 ≤ f a W h := by
      rw [← div_self ha.ne', ← linear ha haw (le_refl a)]
      exact monotonicity ha haw hh
    exact iff_of_true (hb.trans h₁) ((mul_le_of_le_one_right ha.le hb).trans hh)

theorem cap (ha : 0 < a) (haw : a ≤ W) (h : ℝ) : f a W h ≤ 3/2 + h/W := by
  let b := width a W
  obtain ⟨hb, hba⟩ := width_bounds ha haw
  change 0 ≤ b at hb
  change b ≤ a at hba
  have hub : 2*b*h - (max (h-a) 0 ^ 2 - max (h-a-b) 0 ^ 2) ≤ 3*a^2 := by
    have hmid : 2*b*a + b^2 ≤ 3*a^2 := by nlinarith
    refine le_trans ?_ hmid
    rcases le_total (h-a) 0 with h₀|h₀
    · rw [max_eq_right h₀, max_eq_right (sub_nonpos.mpr (h₀.trans hb))]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb h₀]
    rw [max_eq_left h₀]
    rcases le_total (h-a-b) 0 with h₁|h₁
    · rw [max_eq_right h₁]
      nlinarith [sq_nonneg (h-a-b)]
    · rw [max_eq_left h₁]
      exact le_of_eq (by ring)
  have he : h/a = h/W + b*h/a^2 := by
    unfold b width
    have hw := ha.trans_le haw
    field_simp
    ring
  unfold f
  rw [he]
  change h/W + b*h/a^2 - (max (h-a) 0 ^ 2 - max (h-a-b) 0 ^ 2)/(2*a^2) ≤ _
  have hh := (div_le_iff₀ (show 0 < 2*a^2 by positivity)).mpr
    (show 2*b*h - (max (h-a) 0 ^ 2 - max (h-a-b) 0 ^ 2) ≤ 3/2*(2*a^2) by linarith)
  linarith only [show b*h/a^2 - (max (h-a) 0 ^ 2 - max (h-a-b) 0 ^ 2)/(2*a^2) ≤ 3/2
    from (by convert hh using 1; ring)]

theorem cap_lt_two (ha : 0 < a) (haw : a ≤ W) {s T t : ℝ}
    (hw : W = 8*T*t) (ht : 0 < t) (hs : s < T) (hh : h ≤ t * (4*s)) :
    f a W h < 2 := by
  refine (cap ha haw h).trans_lt ?_
  have hl : h/W < 1/2 := by
    rw [div_lt_iff₀ (ha.trans_le haw), hw]
    nlinarith
  linarith

variable {α m t T z L : ℝ}

/-- The two identities fixing the normalisation of the kernel. -/
theorem balance (ha : 0 < a) (haw : a ≤ W) (hW : W = 8*T*t)
    (ht : 0 < t) (hm : 0 < m) (hα : α = 1 / (2*t*m*slope a W h)) :
    m*α*slope a W h = 1/(2*t) ∧ W*m*α*slope a W h = 4*T := by
  have hs := slope_pos ha haw h
  have h₁ : m*α*slope a W h = 1/(2*t) := by rw [hα]; field_simp
  exact ⟨h₁, calc
    _ = W * (m*α*slope a W h) := by ring
    _ = 4*T := by rw [h₁, hW]; field_simp; ring⟩

theorem extension_taylor (ha : 0 < a) (haw : a ≤ W) {δ : ℝ} (hk : h-δ ≤ k) :
    f a W h - f a W k ≤ slope a W h * δ + δ^2 / (2*a^2) := by
  have hb := (abs_le.mp (taylor ha haw h (h-δ))).1
  rw [sub_right_comm h δ h, sub_self, zero_sub, neg_sq] at hb
  linarith only [hb, monotonicity ha haw hk]

/-- The height decrement involves the logarithm at a negative argument. -/
theorem log_loss (hm : 1 ≤ m) (hα : 0 ≤ α) (hsmall : α ≤ 1/6) :
    0 ≤ -(m-1)*Real.log (1-α) ∧ -(m-1)*Real.log (1-α) ≤ (6/5)*(m*α) := by
  have hp : 0 < 1-α := by linarith
  have hn := Real.log_nonpos hp.le (sub_le_self _ hα)
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hu : -Real.log (1-α) ≤ 6/5*α := by
    have hl' : (1-α)⁻¹ ≤ 1 + 6/5*α := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith
    linarith
  rw [neg_mul, ← mul_neg]
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  exact (mul_le_mul (sub_le_self m zero_le_one) hu (by linarith)
    (by linarith)).trans (le_of_eq (by ring))

/-- Local extension bound with an explicit sufficient condition on the
curvature error. This version does not require the new height to be feasible. -/
theorem loss (ha : 0 < a) (haw : a ≤ W) (ht : 0 < t)
    (hm : 1 ≤ m) (hα : 0 ≤ α) (hsmall : α ≤ 1/6)
    (hb : m*α*slope a W h = 1/(2*t))
    (he : 15*t*((6/5)*(m*α))^2 ≤ 2*a^2)
    (hk : h + (m-1)*Real.log (1-α) ≤ k) :
    f a W h - 2/(3*t) ≤ f a W k := by
  let δ := -(m-1)*Real.log (1-α)
  have hd : h-δ ≤ k := by unfold δ; linarith
  obtain ⟨hδ, hδ'⟩ := log_loss hm hα hsmall
  have hl : slope a W h * δ ≤ 3/(5*t) := by
    calc
      _ ≤ slope a W h * (6/5*(m*α)) :=
        mul_le_mul_of_nonneg_left hδ' (slope_pos ha haw h).le
      _ = 6/5 * (m*α*slope a W h) := by ring
      _ = _ := by rw [hb]; ring
  have hq : δ^2 / (2*a^2) ≤ 1/(15*t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ hδ' 2) (by positivity)).trans he
  have hs : 3/(5*t) + 1/(15*t) = 2/(3*t) := by ring
  linarith only [hs, hl, hq, extension_taylor ha haw hd]

/-- A lower quadratic bound for the logarithm on the entire positive ray. -/
theorem log_quadratic {x : ℝ} (hx : 0 ≤ x) : x - x^2/2 ≤ Real.log (1+x) := by
  let g := fun t : ℝ => Real.log (1+t) - t + t^2/2
  let d := fun t : ℝ => 1/(1+t) - 1 + t
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (d t) t := by
    intro t ht
    have hp : 0 < 1+t := by linarith [Set.mem_Ici.mp ht]
    have hi := hasDerivAt_id' t
    convert ((((hi.const_add 1).log hp.ne').fun_sub hi).fun_add ((hi.fun_pow 2).div_const 2))
      using 1
    unfold d
    norm_num
  have hm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have hp : 0 < 1+t := by linarith
    unfold d
    have hl : 1-t ≤ 1/(1+t) := by rw [le_div_iff₀ hp]; nlinarith [sq_nonneg t]
    linarith
  have he := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  simp [g] at he
  linarith

theorem restriction_taylor (ha : 0 < a) (haw : a ≤ W) {δ : ℝ} (hk : h+δ ≤ k) :
    slope a W h * δ - δ^2/(2*a^2) ≤ f a W k - f a W h := by
  have hb := (abs_le.mp (taylor ha haw h (h+δ))).1
  rw [add_sub_cancel_left] at hb
  linarith only [hb, monotonicity ha haw hk]

/-- The actual change k-h can be arbitrarily large. The remainder here
uses only the smaller interval that is forced by the kernel threshold. -/
theorem restriction_gain (ha : 0 < a) (haw : a ≤ W)
    (hm : 0 ≤ m) (hα : 0 ≤ α) (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hb : W*m*α*slope a W h = 4*T)
    (hmono : h ≤ k) (hk : m*Real.log (1+α*z)-L ≤ k-h) :
    4*T*z - W*slope a W h * L - (2*T*α*z^2 + W*(m*α*z)^2/(2*a^2)) ≤
      W * (f a W k - f a W h) := by
  have hw := ha.trans_le haw
  let δ := max (m*Real.log (1+α*z)-L) 0
  have hd : h+δ ≤ k := by
    have hd' : δ ≤ k-h := max_le hk (sub_nonneg.mpr hmono)
    linarith
  have hpos : 0 ≤ δ := le_max_right _ _
  have hupper : δ ≤ m*α*z := by
    apply max_le _ (by positivity)
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+α*z by positivity)
    have hmul := mul_le_mul_of_nonneg_left hlog hm
    linarith
  have hlower : m*(α*z-(α*z)^2/2)-L ≤ δ :=
    (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (log_quadratic (mul_nonneg hα hz)) hm) L).trans (le_max_left _ _)
  have hs := mul_le_mul_of_nonneg_left hlower (slope_pos ha haw h).le
  have he := div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos hupper 2)
    (show 0 ≤ 2*a^2 by positivity)
  have ht := mul_le_mul_of_nonneg_left
    ((sub_le_sub hs he).trans (restriction_taylor ha haw hd)) hw.le
  calc
    _ = W * (slope a W h * (m*(α*z-(α*z)^2/2)-L) - (m*α*z)^2/(2*a^2)) := by
      rw [← hb, show 2*T = (W*m*α*slope a W h)/2 by linarith]
      ring
    _ ≤ _ := ht

theorem joint_gain (ha : 0 < a) (haw : a ≤ W)
    (hm : 0 ≤ m) (hα : 0 ≤ α) (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hb : W*m*α*slope a W h = 4*T) (hmono : h ≤ k)
    (hk : m*Real.log (1+α*z)-L ≤ k-h)
    (he : 2*T*α*z^2 + W*(m*α*z)^2/(2*a^2) ≤ 1)
    {C : ℝ} (hcharge : W/a * L ≤ C) :
    4*T*z - C - 1 ≤ W * (f a W k - f a W h) := by
  have hs : W*slope a W h * L ≤ C := by
    rw [div_eq_mul_one_div W a] at hcharge
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (slope_bounds ha haw h).2 (ha.trans_le haw).le) hL).trans hcharge
  exact (sub_le_sub (sub_le_sub_left hs _) he).trans
    (restriction_gain ha haw hm hα hz hL hb hmono hk)

/-- Only the selected coordinates are charged. The comparison with B is
one comparison for the same restriction, not a sum of separate comparisons. -/
theorem joint_sum {ι : Type*} (I J : Finset ι) (hJ : J ⊆ I)
    (a W H K z : ι → ℝ) {T C B : ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (haw : ∀ i ∈ I, a i ≤ W i) (hmono : ∀ i ∈ I, H i ≤ K i)
    (hcost : ∑ i ∈ I, W i * (f (a i) (W i) (K i) - f (a i) (W i) (H i)) ≤ B)
    (hg : ∀ i ∈ J, 4*T*z i - C - 1 ≤
      W i * (f (a i) (W i) (K i) - f (a i) (W i) (H i))) :
    4*T*(∑ i ∈ J, z i) - (C+1)*J.card ≤ B := by
  calc
    _ = ∑ i ∈ J, (4*T*z i - C - 1) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const]
      simp only [nsmul_eq_mul]
      ring
    _ ≤ _ := (sum_le_sum hg).trans
      ((sum_le_sum_of_subset_of_nonneg hJ (fun i hi _ =>
        (sub_nonneg.mpr (hmono i hi)).trans
          (increment (ha i hi) (haw i hi) (hmono i hi)))).trans hcost)

/-- The polynomial size conditions used in both Taylor estimates.
The elementary estimates already work with K ≥ r^230. -/
theorem error_bounds {r K : ℝ} (hr : 32 ≤ r) (hK : r^230 ≤ K)
    (ht : 0 < t) (htK : t ≤ K) (hm : 0 ≤ m) (hmK : m ≤ K)
    (ha : K/r^3 ≤ a) (hα : 0 ≤ α) (hαK : α ≤ r^10/K)
    (hTr : T ≤ r^2) (hW : W ≤ r^2*K)
    (hz : 0 ≤ z) (hzr : z ≤ r^100) :
    α ≤ 1/6 ∧ 15*t*((6/5)*(m*α))^2 ≤ 2*a^2 ∧
      2*T*α*z^2 + W*(m*α*z)^2/(2*a^2) ≤ 1 := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hk := ht.trans_le htK
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hpow (n : ℕ) (hn : n ≤ 229) : 32*r^n ≤ K := by
    calc
      _ ≤ r*r^n := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = r^(n+1) := (pow_succ' _ _).symm
      _ ≤ r^230 := pow_le_pow_right₀ hr₁ (by omega)
      _ ≤ _ := hK
  have hb : m*α ≤ r^10 := by
    have hl := mul_le_mul_of_nonneg_right hmK hα
    rw [mul_comm K] at hl
    exact hl.trans ((le_div_iff₀ hk).mp hαK)
  refine ⟨hαK.trans ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hk (by norm_num)]
    linarith [hpow 10 (by norm_num), pow_nonneg hr₀.le 10]
  · calc
      _ ≤ 15*K*((6/5)*r^10)^2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hb (by norm_num)) 2) (by positivity) (by positivity)
      _ ≤ 2*(K/r^3)^2 := by
        field_simp
        linarith [hpow 26 (by norm_num), pow_nonneg hr₀.le 26]
      _ ≤ 2*a^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha _) (by norm_num)
  · have h₁ : 2*T*α*z^2 ≤ 1/2 := by
      calc
        _ ≤ 2*r^2*(r^10/K)*(r^100)^2 :=
          mul_le_mul (mul_le_mul (by linarith) hαK hα (by positivity))
            (pow_le_pow_left₀ hz hzr _) (by positivity) (by positivity)
        _ ≤ 1/2 := by
          field_simp
          linarith [hpow 212 (by norm_num), pow_nonneg hr₀.le 212]
    have h₂ : W*(m*α*z)^2/(2*a^2) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ r^2*K*(r^10*r^100)^2*2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hW
            (pow_le_pow_left₀ (by positivity) (mul_le_mul hb hzr hz (by positivity)) _)
            (by positivity) (by positivity)) (by norm_num)
        _ ≤ 1*(2*(K/r^3)^2) := by
          field_simp
          linarith [hpow 228 (by norm_num), pow_nonneg hr₀.le 228]
        _ ≤ _ := by
          have hp := pow_le_pow_left₀ (by positivity) ha 2
          linarith
    linarith

/-- Explicit charge using the prescribed lower bound for the margin v. -/
theorem charge {b v η r : ℝ} (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
    (hη : 0 < η) (hr : 0 < r) (hT : 0 ≤ T)
    (hw : W = 8*T*t) (ha : a = t*v/b)
    (hmargin : η*b/r * L ≤ v) : W/a * L ≤ 8*T*r/η := by
  rw [hw, ha]
  calc
    _ = 8*T * (b * L / v) := by field_simp
    _ ≤ 8*T * (r/η) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ hv hη]
      rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hmargin
      linarith
    _ = _ := by ring

/-- Coarse bounds for the normalization used by the tail estimates. -/
theorem normalize {r K : ℝ} (hr : 32 ≤ r) (ht : 0 < t) (htK : t ≤ K)
    (hm : K/r^3 ≤ m) (hmK : m ≤ K) (ha : K/r^3 ≤ a) (haw : a ≤ W)
    (hW : W = 8*T*t) (hTr : 8*T ≤ r^2)
    (hα : α = 1 / (2*t*m*slope a W h)) :
    (1/r^4)/K ≤ slope a W h ∧ slope a W h ≤ r^3/K ∧
    (1/r^4)/K ≤ α ∧ α ≤ r^10/K ∧ 1/r^4 ≤ m*α := by
  have hr₀ : 0 < r := by linarith
  have hk := ht.trans_le htK
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hw := ha₀.trans_le haw
  have hs := slope_bounds ha₀ haw h
  have hs₀ := slope_pos ha₀ haw h
  have hnormal : (m * α) = 1 / (2*t*slope a W h) := by rw [hα]; field_simp
  have hmin : 1/r^4 ≤ m*α := by
    rw [hnormal]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ 2*K*(1/(K/r^3)) :=
        mul_le_mul (by linarith) (hs.2.trans (one_div_le_one_div_of_le (by positivity) ha))
          hs₀.le (by positivity)
      _ ≤ r^4 := by
        field_simp
        linarith
  have hα₀ : 0 < α := by rw [hα]; positivity
  refine ⟨?_, ?_, ?_, ?_, hmin⟩
  · rw [div_div]
    apply le_trans _ hs.1
    rw [div_le_div_iff₀ (by positivity) hw]
    calc
      _ = 8*T*t := by simp [hW]
      _ ≤ r^2*K := mul_le_mul hTr htK ht.le (by positivity)
      _ ≤ _ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num)) hk.le
  · have hu := hs.2.trans (one_div_le_one_div_of_le (by positivity) ha)
    simpa using hu
  · rw [div_le_iff₀ hk, mul_comm α]
    exact hmin.trans (mul_le_mul_of_nonneg_right hmK hα₀.le)
  · have hma : m * α ≤ r^2 := by
      rw [hnormal]
      calc
        _ ≤ 1/(2*t*(1/W)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs.1 (by positivity))
        _ = 4*T := by field_simp; linarith
        _ ≤ _ := by linarith [sq_nonneg r]
    have hl := (mul_le_mul_of_nonneg_right hm hα₀.le).trans hma
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ hk, mul_comm α]
    apply hl.trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)

/-- Both estimates for one old height and one fixed normalization. In the
first implication the new height may decrease, in the second only its
lower bound matters. The variable L represents log M. -/
theorem moves {r K C : ℝ} (hr : 32 ≤ r) (hK : r^230 ≤ K)
    (ht : 0 < t) (htK : t ≤ K) (hm : K/r^3 ≤ m) (hm₁ : 1 ≤ m) (hmK : m ≤ K)
    (ha : K/r^3 ≤ a) (haw : a ≤ W) (hW : W = 8*T*t) (hTr : 8*T ≤ r^2)
    (hα : α = 1 / (2*t*m*slope a W h))
    (hz : 0 ≤ z) (hzr : z ≤ r^100) (hL : 0 ≤ L) (hcharge : W/a*L ≤ C) :
    (∀ k, h + (m-1)*Real.log (1-α) ≤ k → f a W h - 2/(3*t) ≤ f a W k) ∧
    (∀ k, h ≤ k → m*Real.log (1+α*z)-L ≤ k-h →
      4*T*z-C-1 ≤ W*(f a W k - f a W h)) := by
  have hr₀ : 0 < r := by linarith
  have hk := ht.trans_le htK
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hm₀ : 0 < m := by linarith
  have hs := slope_pos ha₀ haw h
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  have hαK := (normalize hr ht htK hm hmK ha haw hW hTr hα).2.2.2.1
  have hW' : W ≤ r^2*K := by rw [hW]; exact mul_le_mul hTr htK ht.le (by positivity)
  have hT : T ≤ r^2 := by linarith [sq_nonneg r]
  obtain ⟨hsmall, he, he'⟩ := error_bounds hr hK ht htK hm₀.le hmK ha hα₀ hαK hT hW' hz hzr
  obtain ⟨hb, hb'⟩ := balance ha₀ haw hW ht hm₀ hα
  exact ⟨fun _ => loss ha₀ haw ht hm₁ hα₀ hsmall hb he,
    fun _ hmono hinc => joint_gain ha₀ haw hm₀.le hα₀ hz hL hb' hmono hinc he' hcharge⟩

end MR.Scale
end
end

/-! # Lengths -/
section
/-! The spine-length and falling-factorial estimates of Section 4. -/
noncomputable section
namespace MR.Lengths

open Real

/-- The accumulated exponent for a deficit `d` in a colour with target `b`. -/
def exponent (b B d : ℝ) (j : ℕ) : ℝ :=
  j * (d - (1 - b/B) * ((j : ℝ) - 1) / 2) / (b - d)

private theorem factor_step {b B d x : ℝ} (hB : 0 < B) (hbB : b ≤ B)
    (hd : 0 < b - d) (hx : x ≤ B) :
    (b - x) * B ≤ exp ((d - (1 - b/B) * x) / (b - d)) * (b - d) * (B - x) := by
  have hn : 0 ≤ 1 - b/B := sub_nonneg.mpr ((div_le_one hB).mpr hbB)
  calc
    (b - x) * B ≤ (b - x) * B + (1 - b/B) * x^2 :=
      le_add_of_nonneg_right (mul_nonneg hn (sq_nonneg x))
    _ = ((d - (1 - b/B) * x) / (b - d) + 1) * (b - d) * (B - x) := by
      rw [add_mul, div_mul_cancel₀ _ hd.ne']
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hd.le) (sub_nonneg.mpr hx)

/-- Bound the exact falling-factorial product by summing the one-step exponents. -/
theorem factorial_product {b B : ℕ} {d : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hd : 0 < (b : ℝ) - d) (j : ℕ) (hj : j ≤ b) :
    (b.descFactorial j : ℝ) * (B : ℝ)^j ≤
      (B.descFactorial j : ℝ) * ((b : ℝ) - d)^j * exp (exponent b B d j) := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le hb hbB)
  induction j with
  | zero => simp [exponent]
  | succ j ih =>
    have hjb : j ≤ b := by omega
    have hjB := hjb.trans hbB
    have hstep := factor_step hB (by exact_mod_cast hbB : (b : ℝ) ≤ B)
      hd (by exact_mod_cast hjB : (j : ℝ) ≤ B)
    have hprod := mul_le_mul (ih hjb) hstep
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hjb)) hB.le)
      (by positivity)
    have hadd : exponent b B d (j+1) = exponent b B d j +
        (d - (1 - (b : ℝ)/B) * j) / (b - d) := by
      simp only [exponent, Nat.cast_add, Nat.cast_one]
      ring
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub hjb, Nat.cast_sub hjB, pow_succ, pow_succ, hadd, exp_add]
    convert hprod using 1 <;> ring

/-- The length choice pays for a deficit and leaves a margin for later extensions. -/
theorem exponent_bound {b B d v : ℝ} (hb : 0 < b) (hB : 0 < B) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hsmall : d + v ≤ b / 2)
    {j t : ℕ} (hjt : j ≤ t) (htb : (t : ℝ) ≤ b)
    (ht : d + v ≤ (1 - b/B) * ((t : ℝ) - 1) / 2) :
    exponent b B d j ≤ -((t : ℝ) * v / b) + 3 / 2 * ((t : ℝ) - j) := by
  have hp : 0 < b - d := by linarith
  have hj : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have hgap : 0 ≤ (t : ℝ) - j := sub_nonneg.mpr hj
  have hdiff : d - (1 - b/B) * ((j : ℝ) - 1) / 2 ≤ ((t : ℝ) - j) / 2 - v := by
    linarith [mul_nonneg (div_nonneg hb.le hB.le) hgap]
  have ha : (j : ℝ) * (((t : ℝ) - j) / 2) / (b-d) ≤ (t : ℝ) - j := by
    apply (div_le_iff₀ hp).mpr
    have hu : (j : ℝ) / 2 ≤ b - d := by linarith
    linarith [mul_le_mul_of_nonneg_left hu hgap]
  have hc : (j : ℝ) * v / b ≤ (j : ℝ) * v / (b-d) :=
    div_le_div_of_nonneg_left (mul_nonneg hj0 hv) hp (by linarith)
  have he : ((t : ℝ) - j) * v / b ≤ ((t : ℝ) - j) / 2 := by
    apply (div_le_iff₀ hb).mpr
    linarith [mul_le_mul_of_nonneg_left (show v ≤ b/2 by linarith) hgap]
  calc
    exponent b B d j ≤ (j : ℝ) * (((t : ℝ) - j) / 2 - v) / (b-d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hj0) hp.le
    _ ≤ ((t : ℝ) - j) - (j : ℝ) * v / b := by
      rw [mul_sub, sub_div]
      exact sub_le_sub ha hc
    _ ≤ _ := by
      rw [sub_mul, sub_div] at he
      linarith

/-- The integer length (t_i) of the manuscript, including the terminal case. -/
def prescribedLength (b B : ℕ) (d v : ℝ) : ℕ :=
  1 + min b ⌈2 * (d + v) / (1 - (b : ℝ)/B)⌉₊

/-- Active colours are precisely those for which the cap in the length formula
does not apply. Here we derive both quantitative consequences of activity. -/
theorem active_bounds {b B t : ℕ} {d v : ℝ} (hbB : b < B)
    (ht : t = prescribedLength b B d v) (hta : t ≤ b) :
    d + v ≤ (1 - (b : ℝ) / B) * ((t : ℝ) - 1) / 2 ∧ d + v ≤ (b : ℝ) / 2 := by
  let q := 2 * (d + v) / (1 - (b : ℝ)/B)
  have hB : (0 : ℝ) < B := by exact_mod_cast Nat.zero_lt_of_lt hbB
  have hden : 0 < 1 - (b : ℝ) / B := sub_pos.mpr ((div_lt_one hB).mpr (by exact_mod_cast hbB))
  change t = 1 + min b ⌈q⌉₊ at ht
  have htq : t = 1 + ⌈q⌉₊ := by omega
  have hq : q ≤ (t : ℝ) - 1 := by
    rw [htq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact Nat.le_ceil q
  have hl := (div_le_iff₀ hden).mp hq
  have hh : d + v ≤ (1 - (b : ℝ) / B) * ((t : ℝ) - 1) / 2 := by linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have htbr : (t : ℝ) ≤ b := by exact_mod_cast hta
  have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg b) hB.le) (sub_nonneg.mpr ht1)
  exact ⟨hh, by linarith⟩

/-- Reassemble the combinatorial product with the exponential gain and the coupling
to the page density. In fact every `C ≥ 3/2` suffices, including the paper's `3`. -/
theorem factorial_bound {b B j t : ℕ} {N ρ d v C : ℝ} (hN : 0 ≤ N)
    (hb : 0 < b) (hbB : b < B) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ht : t = prescribedLength b B d v) (hta : t ≤ b) (hjt : j ≤ t)
    (hC : 3 / 2 ≤ C) :
    let p := exp ρ * ((b : ℝ) - d) / B
    N * exp (ρ * j) * (b.descFactorial j : ℝ) / (B.descFactorial j : ℝ) ≤
      N * p^t * exp (-((t : ℝ) * v / b)) * (exp C / p)^(t-j) := by
  intro p
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hB : (0 : ℝ) < B := by exact_mod_cast (lt_trans hb hbB)
  obtain ⟨hmin, hsmall⟩ := active_bounds hbB ht hta
  have hbd : 0 < (b : ℝ) - d := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hf : 0 < (B.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr ((hjt.trans hta).trans hbB.le)
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hprod := factorial_product hb hbB.le hbd j (hjt.trans hta)
  have he := exponent_bound hbr hB hd hv hsmall hjt (by exact_mod_cast hta) hmin
  have he' : exponent b B d j ≤ -((t : ℝ) * v / b) + C * ((t : ℝ) - j) :=
    he.trans (add_le_add_right (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hjt')) _)
  rw [mul_comm ρ (j : ℝ), exp_natCast_mul]
  calc
    _ = (N * exp ρ ^ j / ((B.descFactorial j : ℝ) * (B : ℝ)^j)) *
        ((b.descFactorial j : ℝ) * (B : ℝ)^j) := by field_simp
    _ ≤ (N * exp ρ ^ j / ((B.descFactorial j : ℝ) * (B : ℝ)^j)) *
        ((B.descFactorial j : ℝ) * ((b : ℝ) - d)^j * exp (exponent b B d j)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = N * p^j * exp (exponent b B d j) := by
      unfold p
      rw [div_pow, mul_pow]
      field_simp
    _ ≤ N * p^j * exp (-((t : ℝ) * v / b) + C * ((t : ℝ) - j)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (by positivity)
    _ = _ := by
      have hpt : p^t = p^j * p^(t-j) := by rw [← pow_add, Nat.add_sub_of_le hjt]
      rw [exp_add, mul_comm C, ← Nat.cast_sub hjt, exp_natCast_mul, div_pow (exp C) p, hpt]
      field_simp

open Finset

/-- Upward rounding, with the step size `u` kept explicit. -/
def rounded (u x : ℝ) := u * (⌈x/u⌉₊ : ℝ)

theorem rounded_bounds {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    x ≤ rounded u x ∧ rounded u x ≤ x + u := by
  have hq := Nat.ceil_lt_add_one (div_nonneg hx hu.le)
  have hh := (div_le_iff₀ hu).mp (Nat.le_ceil (x/u))
  refine ⟨by unfold rounded; rwa [mul_comm], ?_⟩
  have h := mul_le_mul_of_nonneg_left hq.le hu.le
  rwa [mul_add, mul_div_cancel₀ _ hu.ne', mul_one] at h

/-- The total rounded deficit estimate for a vertex whose colour densities sum
to `1 - 1/N`. -/
theorem deficit_sum {r : ℕ} {b D : Fin r → ℝ} {N B u ρ : ℝ}
    (hN : 0 < N) (hB : 0 ≤ B) (hu : 0 < u) (hρ : 0 ≤ ρ)
    (hb : ∑ i, b i = B) (hD : ∑ i, D i = 1 - 1/N)
    (hdef : ∀ i, 0 ≤ b i - exp (-ρ) * B * D i) :
    ∑ i, rounded u (b i - exp (-ρ) * B * D i) ≤ ρ * B + B/N + r*u := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-ρ)) hB
  have he' := mul_le_mul_of_nonneg_right
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ)) (div_nonneg hB hN.le)
  calc
    _ ≤ ∑ i, (b i - exp (-ρ) * B * D i + u) :=
      sum_le_sum (fun i _ => (rounded_bounds hu (hdef i)).2)
    _ = B - exp (-ρ) * B * (1 - 1/N) + r*u := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hb, hD]
      simp
    _ ≤ _ := by
      rw [mul_sub, mul_one, mul_assoc (exp (-ρ)) B (1/N)]
      rw [mul_one_div]
      linarith

/-- A supporting-line estimate for the entropy contribution to the margins. -/
theorem margin_sum {r : ℕ} {b : Fin r → ℝ} {B u η : ℝ}
    (hr : 0 < (r : ℝ)) (hB : 0 < B) (hη : 0 ≤ η)
    (hb : ∑ i, b i = B) (hpos : ∀ i, 0 < b i) :
    ∑ i, (η * b i * (4 + log (B/b i)) / r + u) ≤
      η * (log r + 4) / r * B + r*u := by
  have hpt (i : Fin r) : b i * (4 + log (B/b i)) ≤
      b i * (log r + 4) + (B/r - b i) := by
    have hi := hpos i
    have hl := Real.log_le_sub_one_of_pos (show 0 < B / b i / r by positivity)
    rw [Real.log_div (by positivity) hr.ne'] at hl
    have hh := mul_le_mul_of_nonneg_left hl hi.le
    have hEq : b i * (B / b i / r) = B / r := by field_simp
    rw [mul_sub, mul_sub, hEq] at hh
    linarith
  have hsum : ∑ i, b i * (4 + log (B/b i)) ≤ B * (log r + 4) := by
    refine (sum_le_sum (s := univ) (fun i _ => hpt i)).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, hb, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr.ne']
    simp
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply add_le_add_left
  simp_rw [mul_assoc η (b _)]
  rw [← sum_div, ← mul_sum]
  calc
    _ ≤ η * (B * (log r + 4)) / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hη) hr.le
    _ = _ := by ring

/-- The sum estimate before simplifying the large-`r` constants, including the
lengths of all terminal colours. Here `x` is the bound `log r / r`. -/
theorem total_length {r B : ℕ} {b : Fin r → ℕ} {d v : Fin r → ℝ} {x : ℝ}
    (hx : x < 1) (hb : ∀ i, (b i : ℝ) / B ≤ x)
    (hpos : ∀ i, 0 ≤ d i + v i) :
    (∑ i, (prescribedLength (b i) B (d i) (v i) : ℝ)) ≤
      2 * ((∑ i, d i) + ∑ i, v i) / (1 - x) + 2 * r := by
  have hpt (i : Fin r) : (prescribedLength (b i) B (d i) (v i) : ℝ) ≤
      2 * (d i + v i) / (1 - x) + 2 := by
    have hden : 0 < 1 - (b i : ℝ) / B := by linarith [hb i]
    have hp : 0 ≤ 2 * (d i + v i) := mul_nonneg (by norm_num) (hpos i)
    have hceil := Nat.ceil_lt_add_one (div_nonneg hp hden.le)
    have hdiv := div_le_div_of_nonneg_left hp (sub_pos.mpr hx)
      (show 1 - x ≤ 1 - (b i : ℝ) / B by linarith [hb i])
    unfold prescribedLength
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_min]
    exact (add_le_add_right (min_le_right _ _) _).trans (by linarith)
  refine (sum_le_sum (s := univ) (fun i _ => hpt i)).trans ?_
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm (r : ℝ) 2]

/-- The total spine-length bound with explicit sufficient size assumptions.
`R = ρ B`, `E = B/N` and `U = r u`. -/
theorem total_length_five {r B : ℕ} {b : Fin r → ℕ} {d v : Fin r → ℝ}
    {R E U : ℝ} (hb : ∀ i, (b i : ℝ) / B ≤ 1/10)
    (hpos : ∀ i, 0 ≤ d i + v i)
    (hd : (∑ i, d i) ≤ R + E + U) (hv : (∑ i, v i) ≤ R + U)
    (hE : E ≤ R/20) (hU : U ≤ R/20) (hr : (r : ℝ) ≤ R/10) :
    (∑ i, (prescribedLength (b i) B (d i) (v i) : ℝ)) ≤ 5 * R := by
  have h := total_length (by norm_num) hb hpos
  norm_num at h
  linarith [Nat.cast_nonneg (α := ℝ) r]

/-- A generating-function version of the profile count. A profile of weight
at most `m` contributes at least `2⁻ᵐ` to the sum of its geometric weights. -/
theorem profile_count {r m : ℕ} (S : Finset (Fin r → ℕ)) (hs : ∀ f ∈ S, ∑ i, f i ≤ m) :
    S.card ≤ 2^(m+r) := by
  let box := Fintype.piFinset (fun _ : Fin r => range (m+1))
  have hsub : S ⊆ box := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((single_le_sum (f := f) (fun k _ => Nat.zero_le _) (mem_univ i)).trans
      (hs f hf))
  have hgeom : ∑ k ∈ range (m+1), (1/2 : ℝ)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
    apply (div_le_iff_of_neg (by norm_num : (1/2 : ℝ) - 1 < 0)).mpr
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (m+1)]
  have htotal : (S.card : ℝ) * (1/2 : ℝ)^m ≤ 2^r := by
    calc
      _ = ∑ _ ∈ S, (1/2 : ℝ)^m := by simp
      _ ≤ ∑ f ∈ S, ∏ i, (1/2 : ℝ)^(f i) := by
        apply sum_le_sum
        intro f hf
        rw [prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs f hf)
      _ ≤ ∑ f ∈ box, ∏ i, (1/2 : ℝ)^(f i) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ _ : Fin r, ∑ k ∈ range (m+1), (1/2 : ℝ)^k :=
        (Finset.prod_univ_sum (fun _ : Fin r => range (m+1))
          (fun _ k => (1/2 : ℝ)^k)).symm
      _ = (∑ k ∈ range (m+1), (1/2 : ℝ)^k)^r := by simp
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hgeom _
  rw [one_div, inv_pow, ← div_eq_mul_inv] at htotal
  have hbound := (div_le_iff₀ (by positivity : (0 : ℝ) < 2^m)).mp htotal
  rw [mul_comm, ← pow_add] at hbound
  exact_mod_cast hbound

/-- Some common rounded degree profile retains at least a `2^(-23r)` fraction
of the original candidates. -/
theorem profile_class {r : ℕ} {W : Finset ℕ} (hw : W.Nonempty)
    (f : ℕ → Fin r → ℕ) (hf : ∀ x ∈ W, ∑ i, f x i ≤ 22*r) :
    ∃ X ⊆ W, X.Nonempty ∧ W.card ≤ 2^(23*r) * X.card ∧
      ∃ g : Fin r → ℕ, ∀ x ∈ X, f x = g := by
  classical
  let S := W.image f
  have hcard : S.card ≤ 2^(22*r+r) := by
    apply profile_count
    intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    exact hf x hx
  let fiber := fun g : Fin r → ℕ => W.filter (fun x => f x = g)
  obtain ⟨g, hg, hm⟩ := exists_max_image S (fun g => (fiber g).card) (image_nonempty.mpr hw)
  have hn : (fiber g).Nonempty := by
    obtain ⟨x, hx, heq⟩ := mem_image.mp hg
    exact ⟨x, mem_filter.mpr ⟨hx, heq⟩⟩
  refine ⟨fiber g, filter_subset _ _, hn, ?_, g, fun _ h => (mem_filter.mp h).2⟩
  calc
    W.card = ∑ y ∈ S, (fiber y).card := by
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter,
        filter_true_of_mem (fun x hx => (show f x ∈ S from mem_image_of_mem f hx))]
    _ ≤ S.card * (fiber g).card := by
      simpa using sum_le_card_nsmul S (fun y => (fiber y).card) (fiber g).card hm
    _ ≤ _ := Nat.mul_le_mul_right _ (by rwa [show 23*r = 22*r+r by omega])

/-- Apply the profile count to the actual upward-rounded deficits of Section 4. -/
theorem rounded_class {r : ℕ} {W : Finset ℕ} (hw : W.Nonempty)
    {b : Fin r → ℝ} {D : ℕ → Fin r → ℝ} {N B u ρ : ℝ}
    (hN : 0 < N) (hB : 0 ≤ B) (hu : 0 < u) (hρ : 0 ≤ ρ)
    (hb : ∑ i, b i = B) (hD : ∀ x ∈ W, ∑ i, D x i = 1 - 1/N)
    (hdef : ∀ x ∈ W, ∀ i, 0 ≤ b i - exp (-ρ) * B * D x i)
    (huR : ρ * B = 20 * r * u) (herr : B/N ≤ r*u) :
    ∃ X ⊆ W, X.Nonempty ∧ log (W.card : ℝ) - 23*r*log 2 ≤ log (X.card : ℝ) ∧
      ∃ d : Fin r → ℝ, ∀ x ∈ X, ∀ i, rounded u (b i - exp (-ρ) * B * D x i) = d i := by
  let f : ℕ → Fin r → ℕ := fun x i => ⌈(b i - exp (-ρ) * B * D x i)/u⌉₊
  have hf (x : ℕ) (hx : x ∈ W) : ∑ i, f x i ≤ 22*r := by
    have hs := deficit_sum hN hB hu hρ hb (hD x hx) (hdef x hx)
    change (∑ i, u * (f x i : ℝ)) ≤ ρ * B + B/N + r*u at hs
    rw [← mul_sum, ← Nat.cast_sum] at hs
    have hh : (↑(∑ i, f x i) : ℝ) ≤ 22*r := by
      apply le_of_mul_le_mul_left _ hu
      linarith
    exact_mod_cast hh
  obtain ⟨X, hX, hn, hc, g, hg⟩ := profile_class hw f hf
  refine ⟨X, hX, hn, ?_, fun i => u * (g i : ℝ), ?_⟩
  · have hwpos : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
    have hxpos : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    have hcr : (W.card : ℝ) ≤ (2 : ℝ)^(23*r) * (X.card : ℝ) := by exact_mod_cast hc
    have hlog := Real.log_le_log hwpos hcr
    rw [Real.log_mul (by positivity) hxpos.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
    linarith
  · intro x hx i
    change u * (f x i : ℝ) = _
    rw [hg x hx]

end MR.Lengths
end
end

/-! # Profile -/
section
/-! The degree profile and active-colour parameters of Section 4. -/

noncomputable section
namespace MR.Profile
open Real Finset Lengths Maximum

variable {r K : ℕ} {χ : ℕ → ℕ → Fin r} {W : Finset ℕ}
  {b : Fin r → ℕ} {η : ℝ} {i : Fin r}

def target (W : Finset ℕ) (b : Fin r → ℕ) (η : ℝ) (i : Fin r) (j : ℕ) :=
  (W.card : ℝ) * exp (rho r η * j) * ((b i).descFactorial j : ℝ) /
    ((mass b).descFactorial j : ℝ)

/-- The negation of the conclusion in BookStep for the current colouring. -/
def NoBook (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (b : Fin r → ℕ) (η : ℝ) :=
  ¬ ∃ (i : Fin r) (Q P : Finset ℕ), Pages χ W i Q P ∧
    0 < Q.card ∧ Q.card ≤ b i ∧ target W b η i Q.card ≤ P.card

def degree (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (x : ℕ) (i : Fin r) :=
  ((common χ W i {x}).card : ℝ) / W.card

def stepSize (b : Fin r → ℕ) (η : ℝ) := rho r η * mass b / (20 * r)

def margin (b : Fin r → ℕ) (η : ℝ) (i : Fin r) :=
  η * b i * (4 + log ((mass b : ℝ)/b i)) / r + stepSize b η

theorem degree_sum (χ : ℕ → ℕ → Fin r) {x : ℕ} (hx : x ∈ W) :
    ∑ i, degree χ W x i = 1 - 1 / (W.card : ℝ) := by
  have hw : 0 < W.card := card_pos.mpr ⟨x, hx⟩
  have hw' : (0 : ℝ) < W.card := by exact_mod_cast hw
  have he (i : Fin r) : common χ W i {x} =
      (W.erase x).filter (fun y => χ x y = i) := by
    ext y
    simp only [common, mem_filter, mem_singleton, forall_eq, mem_erase]
    tauto
  simp only [degree, he, ← sum_div, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _),
    card_erase_of_mem hx, Nat.cast_sub hw, Nat.cast_one, sub_div, div_self hw'.ne']

theorem degree_deficit (hn : NoBook χ W b η) (hb : 0 < b i)
    (hB : 0 < (mass b : ℝ)) {x} (hx : x ∈ W) :
    0 < (b i : ℝ) - exp (-rho r η) * mass b * degree χ W x i := by
  have hw : 0 < W.card := card_pos.mpr ⟨x, hx⟩
  have hw' : (0 : ℝ) < W.card := by exact_mod_cast hw
  have hmono : Mono χ i {x} := by simp [Mono]
  have ht : ((common χ W i {x}).card : ℝ) < target W b η i 1 := by
    by_contra! h
    exact hn ⟨i, {x}, _, common_pages (singleton_subset_iff.mpr hx) hmono,
      by simp, by rw [card_singleton]; exact hb, by simpa using h⟩
  simp [target] at ht
  rw [degree, exp_neg]
  field_simp
  rw [lt_div_iff₀ hB] at ht
  linarith

/-- A nonempty common rounded class in the original vertex set. -/
structure Data (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (b : Fin r → ℕ) (η : ℝ) where
  X₀ : Finset ℕ
  h : Fin r → ℝ
  subset : X₀ ⊆ W
  nonempty : X₀.Nonempty
  log_size : log (W.card : ℝ) - 23*r*log 2 ≤ log (X₀.card : ℝ)
  profile : ∀ x ∈ X₀, ∀ i, rounded (stepSize b η)
    ((b i : ℝ) - exp (-rho r η) * mass b * degree χ W x i) = h i
  avoid : Avoid χ W b
  noBook : NoBook χ W b η
  rpos : (0 : ℝ) < r
  ηpos : 0 < η
  ρpos : 0 < rho r η
  Bpos : (0 : ℝ) < mass b
  fraction : ∀ i, (b i : ℝ) / mass b ≤ 1 / 10
  rounding : (mass b : ℝ) / W.card ≤ r * stepSize b η
  large : (r : ℝ) ≤ rho r η * mass b / 10

theorem exists_data (hw : W.Nonempty) (ha : Avoid χ W b)
    (hn : NoBook χ W b η) (hr : (0 : ℝ) < r) (he : 0 < η)
    (hρ : 0 < rho r η) (hB : (0 : ℝ) < mass b)
    (hf : ∀ i, (b i : ℝ) / mass b ≤ 1 / 10)
    (herr : (mass b : ℝ) / W.card ≤ r * stepSize b η)
    (hl : (r : ℝ) ≤ rho r η * mass b / 10) : Nonempty (Data χ W b η) := by
  have hW : (0 : ℝ) < W.card := by exact_mod_cast hw.card_pos
  have hmass : ∑ i, (b i : ℝ) = mass b := by simp [mass]
  have hu : 0 < stepSize b η := by unfold stepSize; positivity
  have heq : rho r η * mass b = 20 * r * stepSize b η := by
    unfold stepSize
    rw [mul_div_cancel₀ _ (by positivity : (20:ℝ) * r ≠ 0)]
  obtain ⟨X, hX, hne, hs, h, hh⟩ := rounded_class hw hW hB.le hu hρ.le hmass
    (fun _ hx => degree_sum χ hx)
    (fun _ hx i => (degree_deficit hn (targets_pos hw ha i) hB hx).le) heq herr
  exact ⟨X, h, hX, hne, hs, hh, ha, hn, hr, he, hρ, hB, hf, herr, hl⟩

namespace Data

variable (D : Data χ W b η)

def t (i : Fin r) := prescribedLength (b i) (mass b) (D.h i) (margin b η i)
def p (i : Fin r) := exp (rho r η) * ((b i : ℝ) - D.h i) / mass b
def a (i : Fin r) := (D.t i : ℝ) * margin b η i / b i
def M (i : Fin r) := exp 3 / D.p i
def q (i : Fin r) :=
  if D.t i ≤ b i then (W.card : ℝ) * D.p i ^ D.t i * exp (-D.a i) else 1

include D

theorem Wpos : 0 < (W.card : ℝ) := by
  exact_mod_cast (D.nonempty.mono D.subset).card_pos

theorem bpos (i : Fin r) : 0 < b i := targets_pos (D.nonempty.mono D.subset) D.avoid i

theorem b_lt (i : Fin r) : b i < mass b := by
  have h := (div_le_iff₀ D.Bpos).mp (D.fraction i)
  have hh : (b i : ℝ) < mass b := by linarith [D.Bpos]
  exact_mod_cast hh

theorem upos : 0 < stepSize b η :=
  div_pos (mul_pos D.ρpos D.Bpos) (mul_pos (by norm_num) D.rpos)

theorem rup : (r : ℝ) * stepSize b η = rho r η * mass b / 20 := by
  have := D.rpos
  unfold stepSize
  field_simp

theorem u_le_margin (i : Fin r) : stepSize b η ≤ margin b η i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hbig : 1 ≤ (mass b : ℝ)/b i :=
    (one_le_div hb).mpr (by exact_mod_cast (D.b_lt i).le)
  have := log_nonneg hbig
  have := D.ηpos
  have := D.rpos
  unfold margin
  exact le_add_of_nonneg_left (by positivity)

theorem margin_pos (i : Fin r) : 0 < margin b η i := D.upos.trans_le (D.u_le_margin i)

theorem hpos (i : Fin r) : 0 < D.h i := by
  obtain ⟨x, hx⟩ := D.nonempty
  have hd := degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)
  exact hd.trans_le ((rounded_bounds D.upos hd.le).1.trans_eq (D.profile x hx i))

theorem tpos (i : Fin r) : 0 < D.t i := by unfold t prescribedLength; omega

theorem terminal (hi : ¬ D.t i ≤ b i) : D.t i = b i + 1 := by
  unfold t prescribedLength at *
  omega

theorem sum_h : ∑ i, D.h i ≤ rho r η * mass b + (mass b : ℝ)/W.card + r * stepSize b η := by
  obtain ⟨x, hx⟩ := D.nonempty
  simp_rw [← D.profile x hx]
  exact deficit_sum D.Wpos D.Bpos.le D.upos D.ρpos.le (by simp [mass]) (degree_sum χ (D.subset hx))
    (fun i => (degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)).le)

theorem sum_margin : ∑ i, margin b η i ≤ rho r η * mass b + r * stepSize b η :=
  margin_sum (b := fun i => (b i : ℝ)) D.rpos D.Bpos D.ηpos.le
    (by simp [mass]) (fun i => by exact_mod_cast D.bpos i)

theorem sum_t : ∑ i, (D.t i : ℝ) ≤ 5 * rho r η * mass b := by
  rw [mul_assoc (5 : ℝ)]
  exact total_length_five D.fraction (fun i => add_nonneg (D.hpos i).le (D.margin_pos i).le)
    D.sum_h D.sum_margin (D.rounding.trans_eq D.rup) D.rup.le D.large

theorem active (hi : D.t i ≤ b i) :
    D.h i + margin b η i ≤ (b i : ℝ) / 2 ∧
    2 * stepSize b η ≤ (D.t i : ℝ) - 1 := by
  obtain ⟨ht, hh⟩ := active_bounds (t := D.t i) (d := D.h i) (v := margin b η i) (D.b_lt i) rfl hi
  have ht1 : (1 : ℝ) ≤ D.t i := by exact_mod_cast (D.tpos i)
  have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg (b i)) D.Bpos.le)
    (sub_nonneg.mpr ht1)
  exact ⟨hh, by linarith [D.hpos i, D.u_le_margin i]⟩

theorem lower_p (hi : D.t i ≤ b i) : (b i : ℝ)/(2 * mass b) ≤ D.p i := by
  have hB := D.Bpos
  have hd : (b i : ℝ)/2 ≤ b i - D.h i :=
    by linarith [(D.active hi).1, D.margin_pos i]
  unfold p
  rw [← div_div, div_le_div_iff_of_pos_right hB]
  exact hd.trans (le_mul_of_one_le_left ((by positivity : (0 : ℝ) ≤ b i / 2).trans hd)
    (Real.one_le_exp D.ρpos.le))

theorem ppos (i : Fin r) (hi : D.t i ≤ b i) : 0 < D.p i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  exact lt_of_lt_of_le (div_pos hb (mul_pos (by norm_num) D.Bpos)) (D.lower_p hi)

theorem degree_lower (i : Fin r) (_hi : D.t i ≤ b i) (x) (hx : x ∈ D.X₀) :
    (W.card : ℝ) * D.p i ≤ (common χ W i {x}).card := by
  have hd := degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)
  have hh := (rounded_bounds D.upos hd.le).1.trans_eq (D.profile x hx i)
  have hb : (b i : ℝ) - D.h i ≤ exp (-rho r η) * mass b * degree χ W x i := by linarith
  have hb' := mul_le_mul_of_nonneg_left hb (exp_pos (rho r η)).le
  rw [← mul_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at hb'
  have hW := D.Wpos
  have hp : D.p i ≤ degree χ W x i :=
    (div_le_iff₀ D.Bpos).mpr (by rwa [mul_comm (degree χ W x i)])
  rw [degree] at hp
  rw [mul_comm]
  exact (le_div_iff₀ hW).mp hp

theorem p_le_one (hi : D.t i ≤ b i) : D.p i ≤ 1 := by
  obtain ⟨x, hx⟩ := D.nonempty
  apply le_of_mul_le_mul_left _ D.Wpos
  rw [mul_one]
  exact (D.degree_lower i hi x hx).trans (by exact_mod_cast card_le_card (filter_subset _ _))

theorem apos (i : Fin r) : 0 < D.a i := by
  have ht : (0 : ℝ) < D.t i := by exact_mod_cast D.tpos i
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  exact div_pos (mul_pos ht (D.margin_pos i)) hb

theorem a_upper (hi : D.t i ≤ b i) : D.a i ≤ (D.t i : ℝ)/2 := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hv : margin b η i ≤ (b i : ℝ)/2 := by linarith [(D.active hi).1, D.hpos i]
  apply (div_le_iff₀ hb).mpr
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (D.t i))]

theorem a_lower (hi : D.t i ≤ b i) (hK : b i ≤ K) :
    2 * stepSize b η ^ 2 / K ≤ D.a i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hu := D.upos
  have ht : 2 * stepSize b η ≤ D.t i := by linarith [(D.active hi).2]
  calc
    _ ≤ (2 * stepSize b η) * stepSize b η / (b i : ℝ) := by
      rw [mul_assoc, ← sq]
      exact div_le_div_of_nonneg_left (by positivity) hb (by exact_mod_cast hK)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul ht (D.u_le_margin i) hu.le (by positivity)) hb.le

theorem qpos (i : Fin r) : 0 < D.q i := by
  unfold q
  split
  · exact mul_pos (mul_pos D.Wpos (pow_pos (D.ppos i ‹_›) _)) (exp_pos _)
  · norm_num

theorem Mpos (hi : D.t i ≤ b i) : 0 < D.M i := div_pos (exp_pos _) (D.ppos i hi)

theorem logM_nonneg (hi : D.t i ≤ b i) : 0 ≤ log (D.M i) := by
  apply log_nonneg
  exact (one_le_div (D.ppos i hi)).mpr ((D.p_le_one hi).trans (one_le_exp (by norm_num)))

theorem logM_upper (hi : D.t i ≤ b i) :
    log (D.M i) ≤ 4 + log ((mass b : ℝ)/b i) := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hB := D.Bpos
  have h := Real.log_le_log (by positivity) (D.lower_p hi)
  rw [log_div hb.ne' (by positivity), log_mul (by norm_num) hB.ne'] at h
  rw [M, log_div (exp_pos _).ne' (D.ppos i hi).ne', log_exp, log_div hB.ne' hb.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem charge_margin (hi : D.t i ≤ b i) :
    η * b i / r * log (D.M i) ≤ margin b η i := by
  have he := D.ηpos
  have hr := D.rpos
  have h := mul_le_mul_of_nonneg_left (D.logM_upper hi)
    (by positivity : (0 : ℝ) ≤ η * b i / r)
  rw [div_mul_eq_mul_div (η * b i) (r : ℝ) (4 + log ((mass b : ℝ)/b i))] at h
  exact h.trans (le_add_of_nonneg_right D.upos.le)

/-- All lengths, including zero, are bounded by the same page budget. -/
theorem target_bound (hi : D.t i ≤ b i) {j : ℕ} (hj : j ≤ D.t i) :
    target W b η i j ≤ D.q i * D.M i ^ (D.t i - j) := by
  rw [q, ite_eq_left hi]
  exact factorial_bound D.Wpos.le (D.bpos i) (D.b_lt i) (D.hpos i).le
    (D.margin_pos i).le rfl hi hj (by norm_num : (3:ℝ)/2 ≤ 3)

theorem goal (i : Fin r) (hi : D.t i ≤ b i) : target W b η i (D.t i) ≤ D.q i := by
  simpa using D.target_bound hi (le_refl _)

theorem page_upper (i : Fin r) (A : Finset ℕ) (hi : D.t i ≤ b i) (hs : A ⊆ D.X₀)
    (hm : Mono χ i A) (hj : A.card ≤ D.t i) :
    ((common χ W i A).card : ℝ) ≤ D.q i * D.M i ^ (D.t i - A.card) := by
  refine le_trans ?_ (D.target_bound hi hj)
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h, target, common]
  · by_contra! hn
    exact D.noBook ⟨i, A, _, common_pages (hs.trans D.subset) hm,
      h.card_pos, hj.trans hi, hn.le⟩

theorem initial_height (i : Fin r) (hi : D.t i ≤ b i) :
    log ((W.card : ℝ) * D.p i ^ D.t i / D.q i) = D.a i := by
  have h := mul_pos D.Wpos (pow_pos (D.ppos i hi) (D.t i))
  rw [q, ite_eq_left hi, ← div_div, div_self h.ne', one_div, ← exp_neg, neg_neg, log_exp]

/-- Upper bound on the height of a partial spine. The zero page count is
covered by the convention log 0 = 0. -/
theorem height_upper (i : Fin r) (A : Finset ℕ) (hi : D.t i ≤ b i) (hs : A ⊆ D.X₀)
    (hm : Mono χ i A) (hj : A.card ≤ D.t i) :
    log (((common χ W i A).card : ℝ)/D.q i) ≤
      ((D.t i - A.card : ℕ) : ℝ) * log (D.M i) := by
  have hh : ((common χ W i A).card : ℝ) / D.q i ≤ D.M i ^ (D.t i - A.card) := by
    rw [div_le_iff₀ (D.qpos i), mul_comm]
    exact D.page_upper i A hi hs hm hj
  rcases (div_nonneg (Nat.cast_nonneg (α := ℝ) (common χ W i A).card) (D.qpos i).le).eq_or_lt
      with h | h
  · rw [← h, log_zero]
    exact mul_nonneg (by positivity) (D.logM_nonneg hi)
  · simpa only [log_pow] using Real.log_le_log h hh

end Data

/-- Elementary size conditions implied by the hypotheses of the book step.
Only a cubic lower bound on K is needed here. -/
theorem exists_of_counterexample (hw : W.Nonempty) (ha : Avoid χ W b)
    (hn : NoBook χ W b η) (hs : 20 ≤ log (r:ℝ)) (he : 1 ≤ η*r)
    (hk : (r:ℝ)^3 ≤ K) (hb : ∀ i, b i ≤ K)
    (hB : (r : ℝ) * K / log r < (mass b : ℝ))
    (hN : (mass b : ℝ) * (log ((mass b : ℝ) / K) - 2) ≤ log W.card) :
    Nonempty (Data χ W b η) := by
  have hr : (0 : ℝ) < r := by
    by_contra! h
    have hrz := le_antisymm h (Nat.cast_nonneg _)
    rw [hrz, log_zero] at hs
    norm_num at hs
  have he0 : 0 < η := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one he) hr.le
  have hs0 : 0 < log (r:ℝ) := by linarith
  have hk0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hk
  have hB0 : (0 : ℝ) < mass b := lt_trans (by positivity) hB
  have hρ : 0 < rho r η := by unfold rho; positivity
  have hW : (0 : ℝ) < W.card := by exact_mod_cast hw.card_pos
  have hs3 : 27 * log (r:ℝ) ≤ r := by
    have h := sum_le_exp_of_nonneg hs0.le 4
    rw [exp_log hr] at h
    norm_num [sum_range_succ, Nat.factorial] at h
    nlinarith [mul_nonneg (show 0 ≤ log (r:ℝ)^2 - 400 by nlinarith) hs0.le]
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have hbig : 27 * (K : ℝ) ≤ mass b := by
    apply le_trans _ hB.le
    rw [le_div_iff₀ hs0]
    linarith [mul_le_mul_of_nonneg_right hs3 hk0.le]
  have hBK : (K : ℝ) ≤ mass b := by linarith
  have hℓ : 1 ≤ log ((mass b : ℝ) / K) - 2 := by
    have h3 : exp 3 ≤ 27 := by
      rw [show (3:ℝ) = ((3 : ℕ):ℝ) * 1 by norm_num, exp_natCast_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le
        (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) 3).trans (by norm_num)
    have := (le_log_iff_exp_le (by positivity : 0 < (mass b:ℝ) / K)).mpr
      (h3.trans ((le_div_iff₀ hk0).mpr hbig))
    linarith
  have hBN : (mass b : ℝ) ≤ W.card := by
    have h1 := mul_le_mul_of_nonneg_left hℓ hB0.le
    linarith [log_le_sub_one_of_pos hW]
  have hR : 20 * (r : ℝ) ≤ rho r η * mass b := by
    have hB3 := hk.trans hBK
    calc
      _ ≤ (η*r) * (log r + 4) * r := by
        have h1 := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ log (r:ℝ) + 4)
        exact mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = rho r η * (r:ℝ)^3 := by unfold rho; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hB3 hρ.le
  refine exists_data hw ha hn hr he0 hρ hB0 ?_ ?_ (by linarith)
  · intro i
    have hi : (b i : ℝ) ≤ K := by exact_mod_cast hb i
    rw [div_le_iff₀ hB0]
    linarith
  · apply le_trans ((div_le_one hW).mpr hBN)
    rw [stepSize, ← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < 20*r)]
    nlinarith [mul_le_mul_of_nonneg_right hR hr.le]

namespace Data
variable (D : Data χ W b η)

/-- Even for the least dense active colour, B/b is at most r³. -/
theorem logM_large (hi : D.t i ≤ b i) (hs : 20 ≤ log (r:ℝ)) (he : 1 ≤ η*r) :
    log (D.M i) ≤ 4 * log r := by
  have hr := D.rpos
  have hB := D.Bpos
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hρ : 10 ≤ rho r η * (r:ℝ)^2 := by
    calc
      _ ≤ (η*r) * (log r + 4) := by
        linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ log (r:ℝ) + 4 by linarith)]
      _ = _ := by unfold rho; field_simp
  have hsmall : (mass b : ℝ) / b i ≤ (r : ℝ)^3 := by
    have hu : 2 * stepSize b η ≤ b i := by
      have ht : (D.t i : ℝ) ≤ b i := by exact_mod_cast hi
      linarith [(D.active hi).2]
    rw [div_le_iff₀ hb]
    calc
      _ ≤ (r : ℝ)^3 * (2 * stepSize b η) := by
        unfold stepSize
        field_simp
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)
  have h := log_le_log (by positivity) hsmall
  rw [log_pow, Nat.cast_ofNat] at h
  linarith [D.logM_upper hi]

include D in
theorem step_lower (hs : 20 ≤ log (r:ℝ))
    (hB : (r : ℝ) * K / log r < (mass b : ℝ)) :
    η*K / (20*r) ≤ stepSize b η := by
  have hr := D.rpos
  have he := D.ηpos
  have hs0 : 0 < log (r:ℝ) := by linarith
  have h := (div_lt_iff₀ hs0).mp hB
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [rho, div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_left h.le he.le,
    mul_nonneg he.le D.Bpos.le]

/-- This strengthened height estimate pays for both the feasibility factor
one third and the upper bound 4 log r on the price of a page. -/
theorem a_large (hi : D.t i ≤ b i) (hK : b i ≤ K) (hs : 20 ≤ log (r:ℝ))
    (he : 2400 * log r ≤ η^2 * r)
    (hB : (r : ℝ) * K / log r < (mass b : ℝ)) :
    12 * log r * ((K : ℝ)/r^3) ≤ D.a i := by
  have hr := D.rpos
  have hη := D.ηpos
  have hk : (0 : ℝ) < K := by exact_mod_cast (D.bpos i).trans_le hK
  calc
    _ ≤ 2 * (η*K / (20*r))^2 / K := by field_simp; linarith
    _ ≤ 2 * stepSize b η ^2 / K := by gcongr; exact D.step_lower hs hB
    _ ≤ _ := D.a_lower hi hK

theorem order {m : ℕ} {H : ℝ} (hi : D.t i ≤ b i) (hK : b i ≤ K)
    (hs : 20 ≤ log (r:ℝ)) (he : 1 ≤ η*r) (he2 : 2400 * log r ≤ η^2 * r)
    (hB : (r : ℝ) * K / log r < (mass b : ℝ))
    (hl : D.a i / 3 ≤ H) (hu : H ≤ (m : ℝ) * log (D.M i)) :
    (K : ℝ)/r^3 ≤ D.a i ∧ (K : ℝ)/r^3 ≤ m := by
  have ha := D.a_large hi hK hs he2 hB
  have hlog := mul_le_mul_of_nonneg_left (D.logM_large hi hs he) (Nat.cast_nonneg m)
  constructor
  · exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 12 * log (r:ℝ))).trans ha
  · apply le_of_mul_le_mul_left _ (by linarith : 0 < 4 * log (r:ℝ))
    linarith

/-- The logarithmic reserve covers every prescribed extension after the
initial pigeonhole loss. The relation 100 T η = r is the paper's choice. -/
theorem budget {T : ℝ} (hs : 200 ≤ log (r:ℝ)) (hk : (r:ℝ)^3 ≤ K)
    (hB : (r : ℝ) * K / log r < (mass b : ℝ))
    (hN : (mass b : ℝ) * (log ((mass b : ℝ) / K) - 2) ≤ log W.card)
    (hT : 0 < T) (hTmax : T ≤ (r:ℝ)^2) (hTη : 100*T*η = r) :
    log (2 * exp T) + 16 * T * (∑ i, (D.t i : ℝ)) ≤ log D.X₀.card := by
  have hr := D.rpos
  have hs0 : 0 < log (r:ℝ) := by linarith
  have hk0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hk
  have hsr := log_le_sub_one_of_pos hr
  have hr200 : 200 ≤ (r : ℝ) := by linarith
  have h2 : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h20 : log 20 ≤ 5 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 20) (by norm_num : (20:ℝ) ≤ 2^5)
    rw [log_pow, Nat.cast_ofNat] at h
    linarith
  have hls : log (log r) ≤ log r / 20 + 4 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < log (r:ℝ) / 20)
    rw [log_div hs0.ne' (by norm_num)] at h
    linarith
  let ℓ := log ((mass b : ℝ)/K) - 2
  have hell : log r - log r / 20 - 6 ≤ ℓ := by
    have hl : (r : ℝ)/log r ≤ (mass b : ℝ)/K := by
      rw [div_le_div_iff₀ hs0 hk0]
      exact ((div_lt_iff₀ hs0).mp hB).le
    have hlog := log_le_log (by positivity) hl
    rw [log_div hr.ne' hs0.ne'] at hlog
    unfold ℓ
    linarith
  have hcost : 80 * T * rho r η ≤ 9 * ℓ / 10 := by
    have heq : 80 * T * rho r η = (4/5) * (log r + 4) := by
      unfold rho
      rw [← mul_div_assoc, div_eq_iff hr.ne']
      calc
        _ = (4/5) * (log r + 4) * (100*T*η) := by ring
        _ = _ := by rw [hTη]
    linarith
  have hK : (K : ℝ) ≤ mass b := by
    apply le_trans _ hB.le
    rw [le_div_iff₀ hs0]
    linarith [mul_le_mul_of_nonneg_right (show log (r:ℝ) ≤ r by linarith) hk0.le]
  have hreserve : log (2 * exp T) ≤ (mass b : ℝ)*ℓ/10 - 23*r*log 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ ℓ by linarith) D.Bpos.le
    have h3 := mul_le_mul_of_nonneg_right hr200 (sq_nonneg (r:ℝ))
    have h4 := mul_le_mul_of_nonneg_right hr200 hr.le
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (23:ℝ)*r)]
  linarith [D.log_size, mul_le_mul_of_nonneg_left D.sum_t hT.le,
    mul_le_mul_of_nonneg_right hcost D.Bpos.le]

end Data
end MR.Profile
end
end

/-! # Model -/
section
/-! The concrete model for the maximisation argument. Every active colour
uses the page law minimising the count at the current tuple. The normalisation
uses the derivative of the same scale as the potential. -/
noncomputable section
namespace MR.Model
open Finset MR.Maximum

/-- In an active coordinate q is the reference count and a is the margin.
Neither input is needed in a terminal coordinate. -/
structure Params (r : ℕ) where
  χ : ℕ → ℕ → Fin r
  W : Finset ℕ
  X₀ : Finset ℕ
  b : Fin r → ℕ
  t : Fin r → ℕ
  T : ℝ
  q : Fin r → ℝ
  a : Fin r → ℝ
  qpos : ∀ i, t i ≤ b i → 0 < q i
  apos : ∀ i, t i ≤ b i → 0 < a i
  aw : ∀ i, t i ≤ b i → a i ≤ 8*T*t i

namespace Params
variable {r : ℕ} (p : Params r)

def m (Q : Spines r) (i : Fin r) : ℕ := p.t i - (Q i).card

def Y (Q : Spines r) (i : Fin r) : Finset ℕ := common p.χ p.W i (Q i)

def H (Q : Spines r) (X : Finset ℕ) (i : Fin r) : ℝ :=
  Page.height (p.q i) (pageCount p.χ p.W i (Q i) X (p.m Q i))

def α (Q : Spines r) (X : Finset ℕ) (i : Fin r) : ℝ :=
  1 / (2 * p.t i * (p.m Q i : ℝ) *
    Scale.slope (p.a i) (8*p.T*p.t i) (p.H Q X i))

def minimum (Q : Spines r) (X : Finset ℕ) (i : Fin r) [Nonempty X] :
    Page.Minimum (incidence p.χ i X) (p.Y Q i) (p.m Q i) :=
  Page.minimizer _ _ _

/-- Outside the candidate set no kernel value is used. -/
def kernel (Q : Spines r) (X : Finset ℕ) (i : Fin r) (x y : ℕ) : ℝ :=
  if p.t i ≤ p.b i then
    if hx : x ∈ X then
      let _ : Nonempty X := ⟨⟨x, hx⟩⟩
      if hy : y ∈ X then
        (p.minimum Q X i).Z (p.α Q X i) ⟨x, hx⟩ ⟨y, hy⟩
      else 0
    else 0
  else 0

def data : Data r where
  χ := p.χ
  X₀ := p.X₀
  t := p.t
  T := p.T
  F i A X := if p.t i ≤ p.b i then
      Scale.f (p.a i) (8*p.T*p.t i)
        (Page.height (p.q i) (pageCount p.χ p.W i A X (p.t i - A.card)))
    else 1
  Z := p.kernel

def pageModel : PageModel p.data p.W p.b where
  q i := if p.t i ≤ p.b i then p.q i else 1
  scale i := if p.t i ≤ p.b i then Scale.f (p.a i) (8*p.T*p.t i) else id
  qpos i := by
    split
    · exact p.qpos i ‹_›
    · exact zero_lt_one
  mono i := by
    split
    · exact Scale.monotonicity (p.apos i ‹_›) (p.aw i ‹_›)
    · exact monotone_id
  zero i := by
    split
    · exact Scale.zero (p.apos i ‹_›) (p.aw i ‹_›)
    · rfl
  formula i A X := by
    by_cases hi : p.t i ≤ p.b i <;> simp [data, hi]

variable {p} {Q : Spines r} {X : Finset ℕ} {i : Fin r}

theorem q_eq (hi : p.t i ≤ p.b i) : p.pageModel.q i = p.q i := by
  simp [pageModel, hi]

theorem scale_eq (hi : p.t i ≤ p.b i) :
    p.pageModel.scale i = Scale.f (p.a i) (8*p.T*p.t i) := by
  simp [pageModel, hi]

theorem F_eq (hi : p.t i ≤ p.b i) (Q : Spines r) (X : Finset ℕ) :
    p.data.F i (Q i) X = Scale.f (p.a i) (8*p.T*p.t i) (p.H Q X i) := by
  simp [data, hi, H, m]

theorem H_eq (p : Params r) (Q : Spines r) (X : Finset ℕ) (i : Fin r) [Nonempty X] :
    p.H Q X i = Page.height (p.q i) (Page.F (incidence p.χ i X) (p.Y Q i) (p.m Q i)) := by
  rw [H, pageCount_eq, Y]

theorem kernel_eq (hi : p.t i ≤ p.b i) (Q : Spines r) [Nonempty X] (x y : X) :
    p.data.Z Q X i x y = (p.minimum Q X i).Z (p.α Q X i) x y := by
  simp [data, kernel, hi, x.property, y.property]

theorem kernel_zero (hi : ¬p.t i ≤ p.b i) (Q : Spines r) (X : Finset ℕ) (x y : ℕ) :
    p.data.Z Q X i x y = 0 := by
  simp [data, kernel, hi]

theorem remaining (hu : Unfinished p.data Q) (i : Fin r) : 2 ≤ p.m Q i := by
  have hi : (Q i).card + 1 < p.t i := hu i
  unfold m
  omega

theorem F_pos (hf : Feasible p.data Q X) (hi : p.t i ≤ p.b i) [Nonempty X] :
    0 < Page.F (incidence p.χ i X) (p.Y Q i) (p.m Q i) := by
  have hh := p.pageModel.count_exceeds hf.nonempty hi (PageModel.feasible_pos hf i)
  rw [q_eq hi, pageCount_eq] at hh
  exact (p.qpos i hi).trans hh

theorem α_pos (hf : Feasible p.data Q X) (hi : p.t i ≤ p.b i) : 0 < p.α Q X i := by
  have hj : (Q i).card < p.t i := hf.room i
  have hm : 0 < p.m Q i := Nat.sub_pos_of_lt hj
  have ht : 0 < p.t i := by omega
  have hs := Scale.slope_pos (p.apos i hi) (p.aw i hi) (p.H Q X i)
  unfold α
  positivity

/-- Sufficient quantitative conditions for the error bounds. -/
structure Numerics (p : Params r) (K : ℝ) : Prop where
  hr : 32 ≤ (r : ℝ)
  hK : (r : ℝ)^230 ≤ K
  hT : 8*p.T ≤ (r : ℝ)^2
  ht : ∀ i, p.t i ≤ p.b i → (p.t i : ℝ) ≤ K
  ha : ∀ i, p.t i ≤ p.b i → K/(r : ℝ)^3 ≤ p.a i
  hm : ∀ Q X, Feasible p.data Q X → Unfinished p.data Q →
    ∀ i, p.t i ≤ p.b i → K/(r : ℝ)^3 ≤ (p.m Q i : ℝ)

/-- The finite-dimensional feature map comes from the actual minimizer,
with an empty feature space for every terminal colour. -/
theorem gram (p : Params r) (hf : Feasible p.data Q X) (hu : Unfinished p.data Q) :
    Selection.Gram (Selection.restrictKernel p.data Q X) := by
  let _ := hf.nonempty.to_subtype
  intro i
  by_cases hi : p.t i ≤ p.b i
  · let u := p.minimum Q X i
    have ha := incidence_indicator p.χ i X
    have hp := F_pos hf hi
    obtain ⟨n, V, hV⟩ := Selection.page_gram (p.Y Q i) u.ν u.C (α_pos hf hi)
      (fun y _ => u.ν_nonneg ha hp y)
    refine ⟨n, V, fun x y => ?_⟩
    exact (kernel_eq hi Q x y).trans
      ((u.centered (remaining hu i) hp _ x y).trans (hV x y))
  · refine ⟨0, fun _ _ => 0, fun x y => ?_⟩
    rw [Selection.restrictKernel, kernel_zero hi]
    simp

variable {K : ℝ}

theorem normalize (hn : p.Numerics K) (hf : Feasible p.data Q X)
    (hu : Unfinished p.data Q) (hi : p.t i ≤ p.b i) :
    (1 / (r : ℝ)^4) / K ≤ p.α Q X i ∧ p.α Q X i ≤ (r : ℝ)^10 / K ∧
      1 / (r : ℝ)^4 ≤ (p.m Q i : ℝ) * p.α Q X i := by
  have hj : (Q i).card < p.t i := hf.room i
  have ht : (0 : ℝ) < p.t i := by exact_mod_cast (show 0 < p.t i by omega)
  have hm : (p.m Q i : ℝ) ≤ p.t i := by exact_mod_cast Nat.sub_le (p.t i) (Q i).card
  exact (Scale.normalize (h := p.H Q X i) (α := p.α Q X i) hn.hr ht
    (hn.ht i hi) (hn.hm Q X hf hu i hi) (hm.trans (hn.ht i hi))
    (hn.ha i hi) (p.aw i hi) rfl hn.hT rfl).2.2

theorem α_small (hn : p.Numerics K) (hf : Feasible p.data Q X)
    (hu : Unfinished p.data Q) (hi : p.t i ≤ p.b i) :
    p.α Q X i ≤ 1/6 := by
  have hj : (Q i).card < p.t i := hf.room i
  have ht : (0 : ℝ) < p.t i := by exact_mod_cast (show 0 < p.t i by omega)
  have hm : (p.m Q i : ℝ) ≤ p.t i := by exact_mod_cast Nat.sub_le (p.t i) (Q i).card
  have htK := hn.ht i hi
  have hW : 8*p.T*p.t i ≤ (r : ℝ)^2 * K :=
    mul_le_mul hn.hT htK ht.le (by positivity)
  have hT : p.T ≤ (r : ℝ)^2 := by linarith [hn.hT, sq_nonneg (r : ℝ)]
  exact (Scale.error_bounds hn.hr hn.hK ht htK (Nat.cast_nonneg _) (hm.trans htK)
    (hn.ha i hi) (α_pos hf hi).le (normalize hn hf hu hi).2.1 hT hW
    (le_refl 0) (by positivity)).1

theorem scalar_loss (hn : p.Numerics K) (hf : Feasible p.data Q X)
    (hu : Unfinished p.data Q) (hi : p.t i ≤ p.b i) :
    Scale.f (p.a i) (8*p.T*p.t i) (p.H Q X i) - 2 / (3 * (p.t i : ℝ)) ≤
    Scale.f (p.a i) (8*p.T*p.t i)
      (p.H Q X i + ↑(p.m Q i - 1) * Real.log (1 - p.α Q X i)) := by
  have hj : (Q i).card < p.t i := hf.room i
  have ht : (0 : ℝ) < p.t i := by exact_mod_cast (show 0 < p.t i by omega)
  have hm : (p.m Q i : ℝ) ≤ p.t i := by exact_mod_cast Nat.sub_le (p.t i) (Q i).card
  have hm1 : 1 ≤ p.m Q i := le_trans (by decide) (remaining hu i)
  have hm1' : (1 : ℝ) ≤ p.m Q i := by exact_mod_cast hm1
  have hmove := Scale.moves (h := p.H Q X i) (α := p.α Q X i) (C := 0)
    hn.hr hn.hK ht (hn.ht i hi) (hn.hm Q X hf hu i hi) hm1' (hm.trans (hn.ht i hi))
    (hn.ha i hi) (p.aw i hi) rfl hn.hT rfl (le_refl 0) (by positivity)
    (le_refl 0) (by simp)
  rw [Nat.cast_sub hm1, Nat.cast_one]
  exact hmove.1 _ le_rfl

/-- This proves Step for the concrete scale and kernel, including the
small-error requirement and the identity with the centred page law. -/
theorem step (p : Params r) (hn : p.Numerics K) : p.pageModel.Step := by
  intro Q X hf hu i hi
  let _ := hf.nonempty.to_subtype
  change p.t i ≤ p.b i at hi
  refine ⟨p.α Q X i, α_pos hf hi, lt_of_le_of_lt (α_small hn hf hu hi) (by norm_num),
    kernel_eq hi Q, ?_⟩
  have hl := scalar_loss hn hf hu hi
  rw [p.H_eq Q X i] at hl
  simp only [scale_eq hi, q_eq hi]
  exact hl

theorem loss (p : Params r) (hn : p.Numerics K) : Selection.Loss p.data := by
  intro Q X hf hu i x hx S hs hs' hc
  exact p.pageModel.loss (p.step hn) hf hu hx hs hs' (fun y hy => (hc y hy).2) i

/-- Lower bound on the old unscaled height before any extension. -/
theorem height_lower (hf : Feasible p.data Q X) (hi : p.t i ≤ p.b i) :
    p.a i / 3 ≤ p.H Q X i := by
  have hj : (Q i).card < p.t i := hf.room i
  have ht : (0 : ℝ) < p.t i := by exact_mod_cast (show 0 < p.t i by omega)
  have hj' : ((Q i).card : ℝ) < p.t i := by exact_mod_cast hj
  have h := hf.height i
  rw [F_eq hi] at h
  have hfrac : 2 * ((Q i).card : ℝ) / (3 * p.t i) ≤ 2/3 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb : (1 : ℝ)/3 ≤ Scale.f (p.a i) (8*p.T*p.t i) (p.H Q X i) := by
    change 1 - 2 * ((Q i).card : ℝ) / (3 * p.t i) ≤ _ at h
    linarith
  have hh := (Scale.feasible_iff (p.apos i hi) (p.aw i hi)
    (show (1 : ℝ)/3 ≤ 1 by norm_num) _).mp hb
  linarith

/-- The upper bound uses only the page envelope at the current spine. -/
theorem height_upper {M : ℝ} (hf : Feasible p.data Q X) (hi : p.t i ≤ p.b i)
    (hbound : ((p.Y Q i).card : ℝ) ≤ p.q i * M ^ p.m Q i) :
    p.H Q X i ≤ (p.m Q i : ℝ) * Real.log M := by
  have hh := p.pageModel.count_exceeds hf.nonempty hi (PageModel.feasible_pos hf i)
  rw [q_eq hi] at hh
  have hq := p.qpos i hi
  have hp : 0 < pageCount p.χ p.W i (Q i) X (p.m Q i) := hq.trans hh
  have hc := (pageCount_upper (χ := p.χ) (W := p.W) (i := i) (A := Q i)
    (m := p.m Q i) hf.nonempty).trans hbound
  have hl := Real.log_le_log (div_pos hp hq)
    ((div_le_iff₀ hq).mpr (hc.trans_eq (mul_comm _ _)))
  rw [Real.log_pow] at hl
  exact hl

/-- A fixed envelope on partial cliques and a numerical margin suffice
for all lower bounds on the remaining length. -/
theorem numerics (p : Params r) (hr : 32 ≤ (r : ℝ)) (hK : (r : ℝ)^230 ≤ K)
    (hT : 8*p.T ≤ (r : ℝ)^2) (ht : ∀ i, p.t i ≤ p.b i → (p.t i : ℝ) ≤ K)
    (ha : ∀ i, p.t i ≤ p.b i → 12 * Real.log r * (K / (r : ℝ)^3) ≤ p.a i)
    {M : Fin r → ℝ} (hM : ∀ i, p.t i ≤ p.b i → Real.log (M i) ≤ 4 * Real.log r)
    (hbound : ∀ i, p.t i ≤ p.b i → ∀ A ⊆ p.X₀, Mono p.χ i A → A.card < p.t i →
      ((common p.χ p.W i A).card : ℝ) ≤ p.q i * M i ^ (p.t i - A.card)) :
    p.Numerics K := by
  have hr' : (0 : ℝ) < r := by linarith
  have hl : 1 ≤ Real.log r := (Real.le_log_iff_exp_le hr').mpr
    (by linarith [Real.exp_one_lt_d9])
  have hk : 0 < K := lt_of_lt_of_le (by positivity) hK
  refine ⟨hr, hK, hT, ht, ?_, ?_⟩
  · intro i hi
    exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 12 * Real.log r)).trans
      (ha i hi)
  · intro Q X hf _ i hi
    have hc := hbound i hi (Q i) (hf.pages i).1 (hf.pages i).2.1 (hf.room i)
    have hu := (height_upper (M := M i) hf hi hc).trans
      (mul_le_mul_of_nonneg_left (hM i hi) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log r by linarith)
    linarith only [height_lower hf hi, hu, ha i hi]

end Params
end MR.Model
end
end

/-! # Bridge -/
section
/-! ## The page model associated to a common degree profile -/
noncomputable section
namespace MR.Profile.Data
open Real Finset Maximum
variable {r K : ℕ} {χ : ℕ → ℕ → Fin r} {W : Finset ℕ} {b : Fin r → ℕ}
  {η lam : ℝ} (D : Data χ W b η)

def params (lam : ℝ) (hl : 1 ≤ lam) : Model.Params r where
  χ := χ
  W := W
  X₀ := D.X₀
  b := b
  t := D.t
  T := lam * r
  q := D.q
  a := D.a
  qpos i _ := D.qpos i
  apos i _ := D.apos i
  aw i hi := by
    have hr : (1:ℝ) ≤ r := by
      exact_mod_cast (show 1 ≤ r from Fin.pos i)
    have ht : (1:ℝ) ≤ lam * r := one_le_mul_of_one_le_of_one_le hl hr
    exact (D.a_upper hi).trans (by
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (D.t i))])

theorem M_one {i : Fin r} (hi : D.t i ≤ b i) : 1 ≤ D.M i :=
  (one_le_div (D.ppos i hi)).mpr ((D.p_le_one hi).trans (one_le_exp (by norm_num)))

theorem M_four {i : Fin r} (hi : D.t i ≤ b i) (h : log (D.M i) ≤ 4 * log r) :
    D.M i ≤ (r : ℝ)^4 := by
  have hr := D.rpos
  rw [← Real.log_le_log_iff (D.Mpos hi) (by positivity), log_pow]
  norm_num
  exact h

theorem pay (hl : 1 ≤ lam) (he : η = 1 / (100 * lam))
    (i : Fin r) (hi : D.t i ≤ b i) :
    weight (D.params lam hl).data i / D.a i * log (D.M i) ≤
       800 * lam^2 * (r : ℝ)^2 := by
  have ht : (0:ℝ) < D.t i := by exact_mod_cast D.tpos i
  have hb : (0:ℝ) < b i := by exact_mod_cast D.bpos i
  have hl' : 0 < lam := by linarith
  have h := Scale.charge hb ht (D.margin_pos i) D.ηpos D.rpos
    (mul_nonneg hl'.le D.rpos.le) rfl (show D.a i = _ from rfl) (D.charge_margin hi)
  refine h.trans (le_of_eq ?_)
  rw [he, one_div, div_inv_eq_mul]
  ring

theorem log_cost (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) :
    log r < lam * (r:ℝ) ∧ 2 * (r:ℝ) ≤ exp (lam * r) := by
  have hr' : (0:ℝ) < r := by linarith
  have ht := le_mul_of_one_le_left hr'.le hl
  have hd := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < r/2)
  rw [log_div hr'.ne' (by norm_num)] at hd
  have htwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  refine ⟨by linarith, ?_⟩
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) hr'.ne']
  linarith

/-- Running the maximisation and returning the book to its original
target, including its precise normalisation. -/
theorem impossible (hχ : SymmetricColour χ) (hr : (100 : ℝ) ≤ r) (hl : 1 ≤ lam)
    (hm : ∀ i, D.t i ≤ b i → log (D.M i) ≤ 4 * log r)
    (hbudget : log (2 * exp (lam * r)) + 16 * (lam * r) * (∑ i, (D.t i : ℝ)) ≤
      log D.X₀.card)
    (hn : (D.params lam hl).Numerics K)
    (hin : Bounds (D.params lam hl).data → Selection.KernelInput (D.params lam hl).data K lam)
    (hs : Selection.Statement r K lam) : False := by
  let p := D.params lam hl
  have ht : 0 < lam * (r : ℝ) := mul_pos (by linarith) D.rpos
  obtain ⟨hlt,hc⟩ := log_cost hr hl
  have hi' : ∀ i, p.data.t i ≤ b i →
      1 ≤ p.pageModel.scale i (Page.height (p.pageModel.q i) (W.card * D.p i ^ D.t i)) := by
    intro i ha
    change p.t i ≤ p.b i at ha
    rw [Model.Params.scale_eq ha, Model.Params.q_eq ha, Page.height]
    change 1 ≤ Scale.f (D.a i) _ (log (_ / D.q i))
    rw [D.initial_height i ha, Scale.linear (D.apos i) (p.aw i ha) le_rfl, div_self (D.apos i).ne']
  have hcap : ∀ i A, p.data.t i ≤ b i → A ⊆ D.X₀ → Mono χ i A → A.card < D.t i →
      p.pageModel.scale i (Page.height (p.pageModel.q i) (common χ W i A).card) ≤ 2 := by
    intro i A ha hA hc' hj
    change p.t i ≤ p.b i at ha
    rw [Model.Params.scale_eq ha, Model.Params.q_eq ha, Page.height]
    have ht' : (0:ℝ) < D.t i := by exact_mod_cast D.tpos i
    refine (Scale.cap_lt_two (D.apos i) (p.aw i ha) rfl ht' hlt ?_).le
    exact (D.height_upper i A ha hA hc' hj.le).trans
      (mul_le_mul (by exact_mod_cast Nat.sub_le (D.t i) A.card) (hm i ha)
        (D.logM_nonneg ha) ht'.le)
  have hgoal : ∀ i, p.data.t i ≤ b i → target W b η i (D.t i) ≤ p.pageModel.q i := by
    intro i ha
    change p.t i ≤ p.b i at ha
    rw [Model.Params.q_eq ha]
    exact D.goal i ha
  have hbnd : Bounds p.data :=
    ⟨hχ, by exact_mod_cast D.rpos, ht, hc, D.tpos, D.nonempty, hbudget,
      p.pageModel.initial D.nonempty (D.nonempty.mono D.subset) D.ppos D.degree_lower hi',
      fun _ _ hf => p.pageModel.cap hcap hf,
      fun _ _ hf _ hS hne => p.pageModel.restrict hf hS hne⟩
  have hext := Selection.localEstimates hs (hin hbnd) (p.loss hn)
  obtain ⟨i,A,P,hp,heq,hpos,hb,ho⟩ := exists_book hbnd hext D.subset D.avoid
    (p.pageModel.last_draw hgoal)
  apply D.noBook
  refine ⟨i,A,P,hp,hpos,hb,?_⟩
  rw [heq]
  exact ho

end MR.Profile.Data
end
end

/-! # Rectangle -/
section
noncomputable section
namespace MR.Rectangle
open Real Finset

/-! Conditional rectangle averages, using only finite sums. -/

variable {ι β : Type*} {A B X : Finset ι} {Y : Finset β}
  {ν : β → ℝ} {f g : β → ℝ} {s : ℝ}

def E (Y : Finset β) (ν f : β → ℝ) := ∑ y ∈ Y, ν y * f y

def P (x : ℝ) := max (x - 1) 0
def N (x : ℝ) := max (1 - x) 0

theorem E_mono (hv : ∀ y ∈ Y, 0 ≤ ν y) (h : ∀ y ∈ Y, f y ≤ g y) :
    E Y ν f ≤ E Y ν g :=
  sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (h y hy) (hv y hy)

theorem E_add : E Y ν (fun y => f y + g y) = E Y ν f + E Y ν g := by
  simp [E, mul_add, sum_add_distrib]

theorem E_sub : E Y ν (fun y => f y - g y) = E Y ν f - E Y ν g := by
  simp [E, mul_sub, sum_sub_distrib]

theorem E_mul {a : ℝ} : E Y ν (fun y => a * f y) = a * E Y ν f := by
  simp [E, mul_sum, mul_left_comm]

theorem E_const (hv : ∑ y ∈ Y, ν y = 1) (a : ℝ) : E Y ν (fun _ => a) = a := by
  rw [E, ← sum_mul, hv, one_mul]

/-- Unlike the positive part, the negative part loses a square root. -/
theorem negative_second (hv : ∀ y ∈ Y, 0 ≤ ν y) (hv1 : ∑ y ∈ Y, ν y = 1)
    (hs : 0 < s) (hf : ∀ y ∈ Y, 0 ≤ f y) (hm : E Y ν f = 1)
    (hp : E Y ν (fun y => P (f y) ^ 2) ≤ (s ^ 2) ^ 2) :
    E Y ν (fun y => N (f y) ^ 2) ≤ s ^ 2 := by
  have h : E Y ν (fun y => (2*s^2) * N (f y)^2) ≤
      E Y ν (fun y => (2*s^2) * (1 - f y) + P (f y)^2 + (s^2)^2) := by
    apply E_mono hv
    intro y hy
    dsimp [P, N]
    rcases le_total (f y) 1 with h | h
    · rw [max_eq_left (by linarith : 0 ≤ 1 - f y),
          max_eq_right (by linarith : f y - 1 ≤ 0)]
      have ht : (1 - f y)^2 ≤ 1 - f y := by nlinarith [hf y hy]
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*s^2),
        sq_nonneg (s^2)]
    · rw [max_eq_right (by linarith : 1 - f y ≤ 0),
          max_eq_left (by linarith : 0 ≤ f y - 1)]
      nlinarith [sq_nonneg (f y - 1 - s^2)]
  rw [E_mul, E_add, E_add, E_mul, E_sub, E_const hv1, hm, E_const hv1] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*s^2)
  linarith

theorem opposite_parts (hv : ∀ y ∈ Y, 0 ≤ ν y) (hs : 0 < s)
    (hp : E Y ν (fun y => P (f y)^2) ≤ (s^2)^2)
    (hn : E Y ν (fun y => N (g y)^2) ≤ s^2) :
    E Y ν (fun y => P (f y) * N (g y)) ≤ s^3 := by
  have h : E Y ν (fun y => (2*s) * (P (f y) * N (g y))) ≤
      E Y ν (fun y => P (f y)^2 + s^2 * N (g y)^2) := by
    apply E_mono hv
    intro y _
    nlinarith [sq_nonneg (P (f y) - s*N (g y))]
  rw [E_mul, E_add, E_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*s)
  linarith [mul_le_mul_of_nonneg_left hn (sq_nonneg s)]

theorem product_lower (hv : ∀ y ∈ Y, 0 ≤ ν y) (hv1 : ∑ y ∈ Y, ν y = 1)
    (hs : 0 < s) (hf : ∀ y ∈ Y, 0 ≤ f y) (hg : ∀ y ∈ Y, 0 ≤ g y)
    (hmf : E Y ν f = 1) (hmg : E Y ν g = 1)
    (hpf : E Y ν (fun y => P (f y)^2) ≤ (s^2)^2)
    (hpg : E Y ν (fun y => P (g y)^2) ≤ (s^2)^2) :
    1 - 2*s^3 ≤ E Y ν (fun y => f y * g y) := by
  have hfg := opposite_parts hv hs hpf (negative_second hv hv1 hs hg hmg hpg)
  have hgf := opposite_parts hv hs hpg (negative_second hv hv1 hs hf hmf hpf)
  have h : E Y ν (fun y => f y + g y - 1 - P (f y) * N (g y) - P (g y) * N (f y))
      ≤ E Y ν (fun y => f y * g y) := by
    apply E_mono hv
    intro y _
    simp only [P, N, max_def]
    split_ifs <;> nlinarith
  rw [E_sub, E_sub, E_sub, E_add, E_const hv1, hmf, hmg] at h
  linarith

/-- A high moment gives a one-sided second moment, by Bernoulli's inequality. -/
theorem pointwise_positive {x U : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hu : 1 ≤ U)
    (hn : 0 < n) (hnm : 2 * n ≤ m) :
    P x ^ 2 ≤ 2*(U-1)^2 + (2*(U/n)^2) * (x/U)^m := by
  have hu0 : 0 < U := by linarith
  have h : max (x-U) 0 ^ 2 ≤ (U/n)^2 * (x/U)^m := by
    rcases le_total x U with h | h
    · rw [max_eq_right (by linarith : x-U ≤ 0), zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [max_eq_left (by linarith : 0 ≤ x-U)]
    have hz : 1 ≤ x/U := (one_le_div hu0).mpr h
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ x/U-1) n
    rw [show 1+(x/U-1) = x/U by ring] at hb
    have h1 : x-U ≤ U/n * (x/U)^n := by
      calc
        x-U = U/n * (n * (x/U-1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ (U/n * (x/U)^n)^2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = (U/n)^2 * (x/U)^(2*n) := by rw [mul_pow, ← pow_mul, Nat.mul_comm n]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hnm) (by positivity)
  have h1 : P x ≤ U - 1 + max (x-U) 0 := by
    apply max_le
    · linarith [le_max_left (x-U) 0]
    · linarith [le_max_right (x-U) 0]
  nlinarith [pow_le_pow_left₀ (show 0 ≤ P x from le_max_right (x-1) 0) h1 2,
    sq_nonneg ((U-1) - max (x-U) 0)]

theorem positive_second {U : ℝ} {m n : ℕ} (hv : ∀ y ∈ Y, 0 ≤ ν y)
    (hv1 : ∑ y ∈ Y, ν y = 1) (hf : ∀ y ∈ Y, 0 ≤ f y)
    (hu : 1 ≤ U) (hn : 0 < n) (hnm : 2*n ≤ m)
    (hm : E Y ν (fun y => f y ^ m) ≤ U^m) :
    E Y ν (fun y => P (f y)^2) ≤ 2*(U-1)^2 + 2*(U/n)^2 := by
  have hu0 : 0 < U := by linarith
  have hb : E Y ν (fun y => (f y / U)^m) ≤ 1 := by
    simp only [E, div_pow, ← mul_div_assoc, ← sum_div]
    exact (div_le_one (by positivity : 0 < U^m)).mpr hm
  have ht := E_mono hv (fun y hy => pointwise_positive (hf y hy) hu hn hnm)
  rw [E_add, E_const hv1, E_mul] at ht
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(U/n)^2)]

/-- The finite layer-cake estimate. Subtract the least positive level m.
The remaining tail has prefactor C exp(-m), leaving C (1-exp(-m))
to pay for m times the number of entries. -/
private theorem layer_sum (S : Finset ι) (D : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ x ∈ S, 0 < D x)
    (htail : ∀ z : ℝ, 0 < z →
      ((S.filter fun x => z ≤ D x).card : ℝ) ≤ C * exp (-z)) :
    ∑ x ∈ S, D x ≤ C := by
  induction S using Finset.strongInductionOn generalizing D C with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · simpa [h] using hC
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image D hs
    let m := D a
    have hm : 0 < m := hp a ha
    have hmass := htail m hm
    rw [filter_true_of_mem (fun x hx => hmin x hx)] at hmass
    let R := S.filter fun x => m < D x
    have hR : R ⊂ S := filter_ssubset.mpr ⟨a, ha, lt_irrefl m⟩
    have hcond : ∀ z : ℝ, 0 < z →
        ((R.filter fun x => z ≤ D x - m).card : ℝ) ≤
          C * exp (-m) * exp (-z) := by
      intro z hz
      have hset : R.filter (fun x => z ≤ D x - m) = S.filter (fun x => m + z ≤ D x) := by
        unfold R
        rw [filter_filter]
        apply filter_congr
        intro x _
        constructor
        · rintro ⟨_, h⟩
          linarith
        · intro h
          constructor <;> linarith
      rw [hset, mul_assoc, ← exp_add, ← neg_add]
      exact htail (m + z) (by positivity)
    have hright := ih R hR (fun x => D x - m) (mul_nonneg hC (exp_nonneg _))
      (fun x hx => sub_pos.mpr (mem_filter.mp hx).2) hcond
    have hsum : ∑ x ∈ R, (D x - m) = ∑ x ∈ S, (D x - m) := by
      apply sum_filter_of_ne
      intro x hx hne
      exact lt_of_le_of_ne (hmin x hx) (Ne.symm (sub_ne_zero.mp hne))
    rw [hsum, sum_sub_distrib, sum_const, nsmul_eq_mul] at hright
    have hleft := mul_le_mul_of_nonneg_right hmass hm.le
    have haux := mul_le_mul_of_nonneg_left (add_one_le_exp m) (mul_nonneg hC (exp_nonneg (-m)))
    rw [mul_assoc C _ (exp m), ← exp_add, neg_add_cancel, exp_zero, mul_one] at haux
    linarith only [hright, hleft, haux]

def avg (A : Finset ι) (F : ι → ℝ) := (∑ x ∈ A, F x) / A.card

theorem conditional_average {a L : ℝ} {F : ι → ℝ}
    (ha : 0 ≤ a) (hL : 0 < L) (hA : A.Nonempty) (hAX : A ⊆ X)
    (hsize : (X.card : ℝ) * exp (-a) ≤ A.card)
    (ht : ∀ z : ℝ, 0 ≤ z →
      ((X.filter fun x => 1 + z ≤ F x).card : ℝ) ≤ X.card * exp (-L * z)) :
    avg A F ≤ 1 + (a+1)/L := by
  let D := fun x => L * (F x - 1) - a
  have hD : ∑ x ∈ A, D x ≤ (A.card : ℝ) := by
    refine le_trans (b := ∑ x ∈ A with 0 < D x, D x) ?_ ?_
    · rw [sum_filter]
      exact sum_le_sum fun x _ => by split <;> simp_all only [le_refl, not_lt]
    apply layer_sum _ _ (by positivity) (fun _ hx => (mem_filter.mp hx).2)
    intro z hz
    have hs : ((A.filter fun x => 0 < D x).filter fun x => z ≤ D x) ⊆
        X.filter fun x => 1 + (a+z)/L ≤ F x := by
      intro x hx
      obtain ⟨hx, hk⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hAX (mem_filter.mp hx).1, ?_⟩
      rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hL]
      dsimp [D] at hk
      linarith
    calc
      _ ≤ ((X.filter fun x => 1 + (a+z)/L ≤ F x).card : ℝ) := by exact_mod_cast card_le_card hs
      _ ≤ X.card * exp (-L * ((a+z)/L)) := ht _ (by positivity)
      _ = X.card * exp (-a) * exp (-z) := by
        rw [mul_assoc, ← exp_add]
        congr 2
        field_simp
        ring
      _ ≤ A.card * exp (-z) := mul_le_mul_of_nonneg_right hsize (exp_nonneg _)
  simp only [D, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hD
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [avg, div_le_iff₀ hAc]
  field_simp
  linarith

variable {m n : ℕ} {a L α : ℝ} {C : ι → β → ℝ}

/-- The dual tail hypothesis (dual), with L = K/r^7. -/
def DualTail (X : Finset ι) (Y : Finset β) (ν : β → ℝ) (C : ι → β → ℝ)
    (m : ℕ) (L : ℝ) : Prop :=
  ∀ v : β → ℝ, (∀ y ∈ Y, 0 ≤ v y) →
    E Y ν (fun y => (v y)^((m : ℝ)/(m-1 : ℝ))) = 1 →
    ∀ z : ℝ, 0 ≤ z → ((X.filter fun x =>
      1+z ≤ E Y ν (fun y => C x y * v y)).card : ℝ) ≤ X.card * exp (-L*z)

def G (A : Finset ι) (C : ι → β → ℝ) (y : β) := avg A fun x => C x y

theorem G_nonneg (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (hAX : A ⊆ X)
    (y) (hy : y ∈ Y) : 0 ≤ G A C y :=
  div_nonneg (sum_nonneg fun x hx => hC x (hAX hx) y hy) (by positivity)

theorem avg_E : avg A (fun x => E Y ν (C x)) = E Y ν (G A C) := by
  simp only [G, avg, E, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]

theorem avg_test : avg A (fun x => E Y ν (fun y => C x y * f y)) =
    E Y ν (fun y => G A C y * f y) := by
  rw [avg_E (C := fun x y => C x y * f y)]
  apply congrArg (E Y ν)
  funext y
  simp only [G, avg, ← sum_mul, div_mul_eq_mul_div]

theorem G_mean (hC : ∀ x ∈ X, E Y ν (C x) = 1)
    (hA : A.Nonempty) (hAX : A ⊆ X) : E Y ν (G A C) = 1 := by
  rw [← avg_E, avg]
  have he : ∑ x ∈ A, E Y ν (C x) = ∑ _x ∈ A, (1 : ℝ) :=
    sum_congr rfl fun x hx => hC x (hAX hx)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [he]
  simp [hAc.ne']

theorem moment_bound_sharp (hm : 2 ≤ m) (ha : 0 ≤ a) (hL : 0 < L)
    (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (ht : DualTail X Y ν C m L)
    (hA : A.Nonempty) (hAX : A ⊆ X) (hsize : (X.card : ℝ) * exp (-a) ≤ A.card) :
    E Y ν (fun y => G A C y ^ m) ≤ (1 + (a+1)/L)^m := by
  by_contra! h
  let S := E Y ν (fun y => G A C y ^ m)
  have hs : 0 < S := lt_trans (by positivity) h
  let U := S ^ (m : ℝ)⁻¹
  have hu : 0 < U := rpow_pos_of_pos hs _
  have huS : U^m = S := rpow_inv_natCast_pow hs.le (by omega)
  let v := fun y => (G A C y / U)^(m-1)
  have hv (y) (hy : y ∈ Y) : 0 ≤ v y :=
    pow_nonneg (div_nonneg (G_nonneg hC hAX y hy) hu.le) _
  have h1 : E Y ν (fun y => (G A C y / U)^m) = 1 := by
    simp only [E, div_pow, ← mul_div_assoc, ← sum_div]
    change S / U^m = 1
    rw [huS, div_self hs.ne']
  have hnorm : E Y ν (fun y => (v y)^((m : ℝ)/(m-1 : ℝ))) = 1 := by
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro y hy
    have hG := div_nonneg (G_nonneg hC hAX y hy) hu.le
    have hmr : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    dsimp only [v]
    rw [← rpow_natCast_mul hG, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      mul_div_cancel₀ _ (by linarith : (m:ℝ)-1 ≠ 0), rpow_natCast]
  have hb := conditional_average ha hL hA hAX hsize (ht v hv hnorm)
  rw [avg_test] at hb
  have h2 : E Y ν (fun y => G A C y * v y) = U := by
    calc
      _ = E Y ν (fun y => U * (G A C y / U)^m) := by
        apply sum_congr rfl
        intro y _
        dsimp only [v]
        rw [show (G A C y / U)^m = (G A C y / U) * (G A C y / U)^(m-1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]]
        rw [← mul_assoc U, mul_div_cancel₀ _ hu.ne']
      _ = U := by rw [E_mul, h1, mul_one]
  rw [h2] at hb
  exact h.not_ge (huS ▸ pow_le_pow_left₀ hu.le hb m : S ≤ (1 + (a+1)/L)^m)

theorem moment_bound (hm : 2 ≤ m) (ha : 0 ≤ a) (hL : 0 < L)
    (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (ht : DualTail X Y ν C m L)
    (hA : A.Nonempty) (hAX : A ⊆ X) (hsize : (X.card : ℝ) * exp (-a) ≤ A.card) :
    E Y ν (fun y => G A C y ^ m) ≤ (1 + (a+2)/L)^m := by
  refine (moment_bound_sharp hm ha hL hC ht hA hAX hsize).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hL.le) _

def kernel (Y : Finset β) (ν : β → ℝ) (C : ι → β → ℝ) (α : ℝ) (x z : ι) :=
  (E Y ν (fun y => C x y * C z y) - 1) / α

theorem avg_affine {F : ι → ℝ} (hA : A.Nonempty) :
    avg A (fun x => (F x - 1) / α) = (avg A F - 1) / α := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  simp only [avg, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  rw [div_right_comm, sub_div, div_self hAc.ne']

theorem rectangle_identity (hA : A.Nonempty) (hB : B.Nonempty) :
    avg A (fun x => avg B (kernel Y ν C α x)) =
    (E Y ν (fun y => G A C y * G B C y) - 1) / α := by
  have he (x : ι) : avg B (kernel Y ν C α x) =
      (E Y ν (fun y => C x y * G B C y) - 1) / α := by
    unfold kernel
    rw [avg_affine hB]
    simp_rw [mul_comm (C x _)]
    rw [avg_test]
  simp_rw [he]
  rw [avg_affine hA, avg_test]

/-- The lower bound on the conditional kernel on every sufficiently large
rectangle. Here s is the square root of the paper's w, and 2n ≤ m. -/
theorem conditional_rectangle (hm : 2 ≤ m) (ha : 0 ≤ a) (hL : 0 < L)
    (hα : 0 < α) (hs : 0 < s) (hn : 0 < n) (hnm : 2*n ≤ m)
    (herr : 2*((a+2)/L)^2 + 2*((1+(a+2)/L)/n)^2 ≤ (s^2)^2)
    (hv : ∀ y ∈ Y, 0 ≤ ν y) (hv1 : ∑ y ∈ Y, ν y = 1)
    (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (hC1 : ∀ x ∈ X, E Y ν (C x) = 1)
    (ht : DualTail X Y ν C m L)
    (hA : A.Nonempty) (hAX : A ⊆ X) (hsa : (X.card : ℝ) * exp (-a) ≤ A.card)
    (hB : B.Nonempty) (hBX : B ⊆ X) (hsb : (X.card : ℝ) * exp (-a) ≤ B.card) :
    -(2*s^3)/α ≤ avg A (fun x => avg B (kernel Y ν C α x)) := by
  have hu : 1 ≤ 1 + (a+2)/L := le_add_of_nonneg_right (by positivity)
  have hp (D : Finset ι) (hd : D.Nonempty) (hdx : D ⊆ X)
      (hsz : (X.card : ℝ) * exp (-a) ≤ D.card) :
      E Y ν (fun y => P (G D C y)^2) ≤ (s^2)^2 := by
    have h := positive_second hv hv1 (G_nonneg hC hdx) hu hn hnm
      (moment_bound hm ha hL hC ht hd hdx hsz)
    rw [add_sub_cancel_left] at h
    exact h.trans herr
  have hb := product_lower hv hv1 hs (G_nonneg hC hAX) (G_nonneg hC hBX)
    (G_mean hC1 hA hAX) (G_mean hC1 hB hBX) (hp A hA hAX hsa) (hp B hB hBX hsb)
  rw [rectangle_identity hA hB]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

section Scales

variable {r t K : ℝ}

theorem scale_error (hr : 100 ≤ r) (ht : r^5 ≤ t)
    (hm : 2 ≤ m) (hord : t^16 / r^3 ≤ (m : ℝ)) :
    2*((t^2+2)/(t^16/r^7))^2 +
      2*((1+(t^2+2)/(t^16/r^7))/((m/2 : ℕ) : ℝ))^2 ≤ ((r^4/t^7)^2)^2 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ hr1).trans ht
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht1
  have hn : 0 < ((m/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m/2 by omega)
  have hmn : (m : ℝ) ≤ 3 * ((m/2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 3 * (m/2) by omega)
  let d := (t^2+2)/(t^16/r^7)
  let w := (r^4/t^7)^2
  have hw : w ≤ 1 := by
    have hrt : r^4 ≤ t^7 :=
      (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 5)).trans
        (ht.trans (le_self_pow₀ ht1 (by decide : 7 ≠ 0)))
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hrt)
  have hd : d ≤ w/2 := by
    have hr2 : 6*t^2 ≤ r*t^2 := by gcongr; linarith
    dsimp [d, w]
    field_simp
    linarith
  have hu : (1+d)/((m/2 : ℕ) : ℝ) ≤ w/2 := by
    have hrt : 12 ≤ r^5*t^2 := calc
      12 ≤ r := by linarith
      _ ≤ r^5 := le_self_pow₀ hr1 (by decide)
      _ ≤ r^5*t^2 := le_mul_of_one_le_right (by positivity) ht2
    calc
      _ ≤ 2/((m/2 : ℕ) : ℝ) := by gcongr; linarith
      _ ≤ 6*r^3/t^16 := by
        have h := (div_le_iff₀ (by positivity : 0 < r^3)).mp (hord.trans hmn)
        field_simp
        linarith
      _ ≤ _ := by dsimp [w]; field_simp; linarith
  have hd0 : 0 ≤ d := by unfold d; positivity
  change 2*d^2 + 2*((1+d)/((m/2 : ℕ) : ℝ))^2 ≤ w^2
  nlinarith [pow_le_pow_left₀ hd0 hd 2, pow_le_pow_left₀ (by positivity) hu 2]

theorem scale_final (hr : 100 ≤ r) (ht : r^5 ≤ t)
    (hα : 1 / (r^4*t^16) ≤ α) :
    -(1/100000 : ℝ) ≤ -(2*(r^4/t^7)^3)/α := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ hr1).trans ht
  have ht0 : 0 < t := by linarith
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hrt : 200000*r^16 ≤ t^5 := calc
    _ ≤ r^9*r^16 := by
      gcongr
      exact le_trans (by norm_num : (200000 : ℝ) ≤ 100^9)
        (pow_le_pow_left₀ (by norm_num) hr 9)
    _ = (r^5)^5 := by ring
    _ ≤ _ := by gcongr
  rw [neg_div, neg_le_neg_iff]
  apply (div_le_iff₀ hα0).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hα (by norm_num : (0:ℝ) ≤ 1/100000))
  field_simp
  linarith

/-- The numerical rectangle conclusion of §3 with the paper's exponents. -/
theorem large_rectangle (hr : 100 ≤ r) (hK : r^1000 ≤ K)
    (hm : 2 ≤ m) (hord : K/r^3 ≤ (m : ℝ)) (hα : 1/(r^4*K) ≤ α)
    (hv : ∀ y ∈ Y, 0 ≤ ν y) (hv1 : ∑ y ∈ Y, ν y = 1)
    (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (hC1 : ∀ x ∈ X, E Y ν (C x) = 1)
    (ht : DualTail X Y ν C m (K/r^7))
    (hA : A.Nonempty) (hAX : A ⊆ X)
    (hsa : (X.card : ℝ) * exp (-(K^(1/8 : ℝ))) ≤ A.card)
    (hB : B.Nonempty) (hBX : B ⊆ X)
    (hsb : (X.card : ℝ) * exp (-(K^(1/8 : ℝ))) ≤ B.card) :
    -(1/100000 : ℝ) ≤ avg A (fun x => avg B (kernel Y ν C α x)) := by
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  let t := K^(1/16 : ℝ)
  have ht0 : 0 < t := by unfold t; positivity
  have htK : t^16 = K := by
    unfold t
    rw [show (1/16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
    exact rpow_inv_natCast_pow hk0.le (by decide)
  have ht2 : t^2 = K^(1/8 : ℝ) := by
    unfold t
    rw [← rpow_mul_natCast hk0.le]
    norm_num
  have ht5 : r^5 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) ht0.le
    rw [htK, ← pow_mul]
    exact (pow_le_pow_right₀ hr1 (by decide : 5*16 ≤ 1000)).trans hK
  have herr := scale_error hr ht5 hm (by rwa [htK] : t^16 / r^3 ≤ (m : ℝ))
  have hfinal := scale_final hr ht5 (by rwa [htK] : 1/(r^4*t^16) ≤ α)
  rw [htK, ht2] at herr
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  exact hfinal.trans (conditional_rectangle hm (by positivity) (by positivity) hα0
    (by positivity) (by omega) (by omega) herr hv hv1 hC hC1 ht hA hAX hsa hB hBX hsb)

end Scales

section Restriction

theorem E_div {a : ℝ} : E Y ν (fun y => f y / a) = E Y ν f / a := by
  simp only [E, ← mul_div_assoc, ← sum_div]

theorem dual_lower {v : β → ℝ} {u : ℝ} (hu : 0 < u) (hm : 2 ≤ m)
    (hv : ∀ y ∈ Y, 0 ≤ ν y) (hf : ∀ y ∈ Y, 0 ≤ f y)
    (hv0 : ∀ y ∈ Y, 0 ≤ v y) (hv1 : E Y ν (fun y => (v y)^((m : ℝ)/(m-1 : ℝ))) = 1)
    (ht : u ≤ E Y ν (fun y => f y * v y)) :
    u^m ≤ E Y ν (fun y => f y ^ m) := by
  let q := (m : ℝ)/(m-1 : ℝ)
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hq : Real.HolderConjugate (m : ℝ) q := Real.HolderConjugate.conjExponent hm'
  have he : E Y ν (fun y => f y * v y / u) ≤
      E Y ν (fun y => (f y ^ m / u^m) / (m:ℝ) + (v y)^q / q) := by
    apply E_mono hv
    intro y hy
    have h := young_inequality_of_nonneg (div_nonneg (hf y hy) hu.le) (hv0 y hy) hq
    rwa [rpow_natCast, div_pow, div_mul_eq_mul_div] at h
  change E Y ν (fun y => v y ^ q) = 1 at hv1
  rw [E_div, E_add, E_div, E_div, E_div, hv1, one_div] at he
  have hu1 := (one_le_div hu).mpr ht
  have he1 : (m:ℝ)⁻¹ ≤ (E Y ν (fun y => f y ^ m) / u^m) / (m:ℝ) := by
    linarith [hq.inv_add_inv_eq_one]
  rw [← one_div] at he1
  exact (one_le_div (by positivity : 0 < u^m)).mp ((div_le_div_iff_of_pos_right hm0).mp he1)

def mix (A : Finset ι) (μ : ι → ℝ) (C : ι → β → ℝ) (y : β) :=
  ∑ x ∈ A, μ x * C x y

theorem mix_test {μ : ι → ℝ} {u : ℝ} (hμ : ∀ x ∈ A, 0 ≤ μ x)
    (hμ1 : ∑ x ∈ A, μ x = 1)
    (ha : ∀ x ∈ A, u ≤ E Y ν (fun y => C x y * f y)) :
    u ≤ E Y ν (fun y => mix A μ C y * f y) := by
  calc
    u = ∑ x ∈ A, μ x * u := by rw [← sum_mul, hμ1, one_mul]
    _ ≤ ∑ x ∈ A, μ x * E Y ν (fun y => C x y * f y) := by
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (ha x hx) (hμ x hx)
    _ = _ := by
      simp only [mix, E, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring

/-- What the restriction comparison and stopping rule give on a nonempty
subset, using the minimizer of the restricted objective as the mixture. -/
def RestrictionBound (X : Finset ι) (Y : Finset β) (ν : β → ℝ) (C : ι → β → ℝ)
    (m : ℕ) : Prop :=
  ∀ A ⊆ X, A.Nonempty → ∃ μ : ι → ℝ, (∀ x ∈ A, 0 ≤ μ x) ∧
    (∑ x ∈ A, μ x = 1) ∧ E Y ν (fun y => mix A μ C y ^ m) ≤ (X.card : ℝ) / A.card

variable {r K : ℝ}

theorem dual_of_restriction (hr : 0 < r) (hm : 2 ≤ m)
    (hord : K/r^3 ≤ (m : ℝ))
    (hv : ∀ y ∈ Y, 0 ≤ ν y) (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y)
    (hCm : ∀ x ∈ X, E Y ν (fun y => C x y ^ m) ≤ (r^4)^m)
    (hrestr : RestrictionBound X Y ν C m) : DualTail X Y ν C m (K/r^7) := by
  intro v hv0 hv1 z hz
  let D := X.filter fun x => 1+z ≤ E Y ν (fun y => C x y * v y)
  change (D.card : ℝ) ≤ X.card * exp (-(K/r^7)*z)
  rcases D.eq_empty_or_nonempty with he | hd
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hdx : D ⊆ X := filter_subset _ _
  have hd0 : (0:ℝ) < D.card := by exact_mod_cast hd.card_pos
  have ht (x) (hx : x ∈ D) : 1+z ≤ E Y ν (fun y => C x y * v y) :=
    (mem_filter.mp hx).2
  have hz1 : 0 < 1+z := by positivity
  have hub : 1+z ≤ r^4 := by
    obtain ⟨x, hx⟩ := hd
    apply le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity)
    exact (dual_lower hz1 hm hv (hC x (hdx hx)) hv0 hv1 (ht x hx)).trans (hCm x (hdx hx))
  obtain ⟨μ, hμ, hμ1, hμm⟩ := hrestr D hdx hd
  have hmix (y) (hy : y ∈ Y) : 0 ≤ mix D μ C y :=
    sum_nonneg fun x hx => mul_nonneg (hμ x hx) (hC x (hdx hx) y hy)
  have he := (dual_lower hz1 hm hv hmix hv0 hv1 (mix_test hμ hμ1 ht)).trans hμm
  have hlog : K/r^7*z ≤ log ((1+z)^m) := by
    rw [log_pow]
    calc
      _ = (K/r^3) * (z/r^4) := by ring
      _ ≤ (m:ℝ) * (z/(1+z)) := by gcongr
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show z / (1+z) = 1 - (1+z)⁻¹ by field_simp; ring]
        exact one_sub_inv_le_log_of_pos hz1
  have hexp : exp (K/r^7*z) ≤ (X.card : ℝ) / D.card :=
    le_trans (exp_le_exp.mpr hlog) (by rwa [exp_log (by positivity : 0 < (1+z)^m)])
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact (le_div_iff₀ hd0).mp hexp

/-- Rectangle estimate directly from the restriction comparison, subset
cost and individual high moments. -/
theorem rectangle_of_restriction (hr : 100 ≤ r) (hK : r^1000 ≤ K)
    (hm : 2 ≤ m) (hord : K/r^3 ≤ (m : ℝ)) (hα : 1/(r^4*K) ≤ α)
    (hv : ∀ y ∈ Y, 0 ≤ ν y) (hv1 : ∑ y ∈ Y, ν y = 1)
    (hC : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ C x y) (hC1 : ∀ x ∈ X, E Y ν (C x) = 1)
    (hCm : ∀ x ∈ X, E Y ν (fun y => C x y ^ m) ≤ (r^4)^m)
    (hrestr : RestrictionBound X Y ν C m)
    (hA : A.Nonempty) (hAX : A ⊆ X)
    (hsa : (X.card : ℝ) * exp (-(K^(1/8 : ℝ))) ≤ A.card)
    (hB : B.Nonempty) (hBX : B ⊆ X)
    (hsb : (X.card : ℝ) * exp (-(K^(1/8 : ℝ))) ≤ B.card) :
    -(1/100000 : ℝ) ≤ avg A (fun x => avg B (kernel Y ν C α x)) := by
  have hr0 : 0 < r := by linarith
  exact large_rectangle hr hK hm hord hα hv hv1 hC hC1
    (dual_of_restriction hr0 hm hord hv hC hCm hrestr) hA hAX hsa hB hBX hsb

end Restriction
end MR.Rectangle
end
end

/-! # Tails -/
section
/-!
# Exponential moments for the simultaneous selection step

All sums use finite, possibly nonuniform weights. The tail-to-moment argument
peels off the smallest positive value, in place of integrating a step function.
No independence of the coordinates is used.
-/

noncomputable section
namespace MR.Tails
open Finset Real
variable {Ω ι : Type*}

/-- Remove the least positive level m. The tail at m/2 bounds the entire mass,
and shifting the surviving levels by m replaces C by C exp(-2τm). -/
private theorem excess (S : Finset Ω) (w u : Ω → ℝ) {C τ : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ τ) (hu : ∀ x ∈ S, 0 < u x)
    (htail : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ S with z < u x, w x ≤ C * exp (-2 * τ * z)) :
    ∑ x ∈ S, w x * (exp (τ * u x) - 1) ≤ C := by
  induction S using Finset.strongInductionOn generalizing u C with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · simpa [h] using hC
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image u hs
    let m := u a
    have hm : 0 < m := hu a ha
    have hmass := htail (m / 2) (by positivity)
    rw [filter_true_of_mem (fun x hx => lt_of_lt_of_le (half_lt_self hm) (hmin x hx)),
      show -2 * τ * (m / 2) = -(τ * m) by ring] at hmass
    let R := S.filter fun x => m < u x
    have hR : R ⊂ S := filter_ssubset.mpr ⟨a, ha, lt_irrefl m⟩
    have hcond : ∀ z : ℝ, 0 ≤ z →
        ∑ x ∈ R with z < u x - m, w x ≤
          C * exp (-2 * τ * m) * exp (-2 * τ * z) := by
      intro z hz
      have hset : R.filter (fun x => z < u x - m) = S.filter (fun x => m + z < u x) := by
        unfold R
        rw [filter_filter]
        apply filter_congr
        intro x _
        constructor
        · rintro ⟨_, h⟩
          linarith
        · intro h
          constructor <;> linarith
      rw [hset, mul_assoc, ← exp_add, ← mul_add]
      exact htail (m + z) (by positivity)
    have hright := ih R hR (fun x => u x - m) (mul_nonneg hC (exp_nonneg _))
      (fun x hx => sub_pos.mpr (mem_filter.mp hx).2) hcond
    have hsum : ∑ x ∈ R, w x * (exp (τ * (u x - m)) - 1) =
        ∑ x ∈ S, w x * (exp (τ * (u x - m)) - 1) := by
      apply sum_filter_of_ne
      intro x hx hne
      by_contra h
      have hx' : u x = m := le_antisymm (le_of_not_gt h) (hmin x hx)
      simp [hx'] at hne
    rw [hsum] at hright
    calc
      _ = (exp (τ * m) - 1) * (∑ x ∈ S, w x) +
            exp (τ * m) * ∑ x ∈ S, w x * (exp (τ * (u x - m)) - 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro x _
          rw [mul_sub τ, exp_sub]
          field_simp
          ring
      _ ≤ (exp (τ * m) - 1) * (C * exp (-(τ * m))) +
            exp (τ * m) * (C * exp (-2 * τ * m)) :=
          add_le_add (mul_le_mul_of_nonneg_left hmass
            (sub_nonneg.mpr (one_le_exp (by positivity))))
            (mul_le_mul_of_nonneg_left hright (exp_nonneg _))
      _ = C := by
          rw [show -2 * τ * m = -(τ * m) + -(τ * m) by ring, exp_add, exp_neg]
          field_simp
          ring

/-- The one-dimensional exponential moment bound on an arbitrary finite set. -/
theorem exp_moment (S : Finset Ω) (w u : Ω → ℝ) {C τ : ℝ}
    (hC : 0 ≤ C) (ht : 0 ≤ τ) (hu : ∀ x ∈ S, 0 ≤ u x)
    (htail : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ S with z < u x, w x ≤ C * exp (-2 * τ * z)) :
    ∑ x ∈ S, w x * exp (τ * u x) ≤ (∑ x ∈ S, w x) + C := by
  let R := S.filter fun x => 0 < u x
  have hcond : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ R with z < u x, w x ≤ C * exp (-2 * τ * z) := by
    intro z hz
    unfold R
    rw [filter_filter, filter_congr (q := fun x => z < u x)
      (fun _ _ => and_iff_right_of_imp (fun h => hz.trans_lt h))]
    exact htail z hz
  have h := excess R w u hC ht (fun _ h => (mem_filter.mp h).2) hcond
  unfold R at h
  rw [sum_filter_of_ne] at h
  · simp_rw [mul_sub, mul_one] at h
    rw [sum_sub_distrib] at h
    linarith
  · intro x hx hne
    by_contra hx'
    have hz := le_antisymm (le_of_not_gt hx') (hu x hx)
    simp [hz] at hne

/-- Joint tails imply the exponential moment estimate for every colour subset.
A second application of the induction hypothesis to a slice controls a tail
under the reweighted measure. -/
theorem joint_exp_moment [DecidableEq ι] (S : Finset Ω) (w : Ω → ℝ)
    (u : ι → Ω → ℝ) (J : Finset ι) {C τ c : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ τ)
    (hu : ∀ i x, 0 ≤ u i x)
    (htail : ∀ I ⊆ J, ∀ z : ι → ℝ, (∀ i ∈ I, 0 ≤ z i) →
      ∑ x ∈ S with (∀ i ∈ I, z i < u i x), w x ≤
        C * exp (c * I.card - 2 * τ * ∑ i ∈ I, z i)) :
    ∑ x ∈ S, w x * exp (τ * ∑ i ∈ J, u i x) ≤ C * (1 + exp c) ^ J.card := by
  induction J using Finset.induction_on generalizing S C with
  | empty =>
    simpa using htail ∅ (by simp) (fun _ => 0) (by simp)
  | @insert a J ha ih =>
    have hbase := ih S hC (fun I hI => htail I (hI.trans (subset_insert a J)))
    let v := fun x => w x * exp (τ * ∑ i ∈ J, u i x)
    have hslice : ∀ t : ℝ, 0 ≤ t →
        ∑ x ∈ S with t < u a x, v x ≤
          (C * exp c * (1 + exp c) ^ J.card) * exp (-2 * τ * t) := by
      intro t ht'
      have hcond : ∀ I ⊆ J, ∀ z : ι → ℝ, (∀ i ∈ I, 0 ≤ z i) →
          ∑ x ∈ S.filter (fun x => t < u a x) with (∀ i ∈ I, z i < u i x), w x ≤
            (C * exp (c - 2 * τ * t)) * exp (c * I.card - 2 * τ * ∑ i ∈ I, z i) := by
        intro I hI z hz
        have hai : a ∉ I := fun h => ha (hI h)
        let y := Function.update z a t
        have hya : y a = t := Function.update_self _ _ _
        have hy : ∀ i ∈ I, y i = z i :=
          fun i hi => Function.update_of_ne (show i ≠ a by rintro rfl; contradiction) _ _
        have hpos : ∀ i ∈ insert a I, 0 ≤ y i := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · rwa [hya]
          · rw [hy i hi]
            exact hz i hi
        have hcut := htail (insert a I) (insert_subset_insert a hI) y hpos
        have hset : S.filter (fun x => ∀ i ∈ insert a I, y i < u i x) =
            (S.filter (fun x => t < u a x)).filter (fun x => ∀ i ∈ I, z i < u i x) := by
          rw [filter_filter]
          apply filter_congr
          intro x _
          rw [forall_mem_insert, hya]
          exact and_congr_right (fun _ => forall_congr' (fun i =>
            forall_congr' (fun hi => by rw [hy i hi])))
        rw [hset, card_insert_of_notMem hai, Nat.cast_add, Nat.cast_one,
          sum_insert hai, hya, sum_congr (s₁ := I) (s₂ := I) rfl hy] at hcut
        rw [mul_assoc, ← exp_add]
        convert hcut using 3
        ring
      have hs := ih _ (mul_nonneg hC (exp_nonneg _)) hcond
      unfold v
      refine hs.trans (le_of_eq ?_)
      rw [show c - 2 * τ * t = c + (-2 * τ * t) by ring, exp_add]
      ring
    have h := exp_moment S v (u a) (by positivity) ht (fun x _ => hu a x) hslice
    calc
      _ = ∑ x ∈ S, v x * exp (τ * u a x) := by
        apply sum_congr rfl
        intro x _
        rw [sum_insert ha, add_comm, mul_add, exp_add]
        simp only [v, mul_assoc]
      _ ≤ _ := h.trans (by
        rw [card_insert_of_notMem ha, pow_succ]
        unfold v
        linarith only [hbase])

/-- The charge per selected colour fits inside the budget in the paper. -/
theorem exp_charge {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) (n : ℕ) :
    (1 + exp (800 * l ^ 2 * r ^ 2 + 1)) ^ n ≤
      exp (1000 * l ^ 2 * r ^ 3 * n / r) := by
  have hr0 : 0 < r := by linarith
  have hh : 1 ≤ l ^ 2 * r ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) (one_le_pow₀ hr)
  let c := 800 * l ^ 2 * r ^ 2 + 1
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hc : 1 ≤ exp c := one_le_exp (by unfold c; positivity)
  have hbound : 1 + exp c ≤ exp (1000 * l ^ 2 * r ^ 2) := by
    calc
      _ ≤ 2 * exp c := by linarith
      _ ≤ exp 1 * exp c := mul_le_mul_of_nonneg_right h2 (exp_nonneg _)
      _ ≤ _ := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        unfold c
        linarith only [hh]
  have hpow := pow_le_pow_left₀ (by positivity) hbound n
  rw [← exp_natCast_mul] at hpow
  convert hpow using 2
  field_simp

/-- Transfer the bounds on the original events to their truncated versions. -/
private theorem joint_clipped [DecidableEq ι] (S : Finset Ω) (w : Ω → ℝ)
    (Z : ι → Ω → ℝ) (J : Finset ι) {r l T : ℝ} {R : ℝ} (hR : 0 ≤ R) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (ht : 0 ≤ T) (hw : ∀ x ∈ S, 0 ≤ w x)
    (htail : ∀ I ⊆ J, ∀ z : ι → ℝ, (∀ i ∈ I, 0 ≤ z i ∧ z i ≤ R) →
      ∑ x ∈ S with (∀ i ∈ I, z i < Z i x), w x ≤
        exp ((800 * l ^ 2 * r ^ 2 + 1) * I.card - 4 * T * ∑ i ∈ I, z i)) :
    ∑ x ∈ S, w x * exp (2 * T * ∑ i ∈ J, min (max (Z i x) 0) R) ≤
      exp (1000 * l ^ 2 * r ^ 3 * J.card / r) := by
  let u := fun i x => min (max (Z i x) 0) R
  have hu : ∀ i x, 0 ≤ u i x :=
    fun i x => le_min (le_max_right _ _) (by positivity)
  have hu1 : ∀ i x, u i x ≤ max (Z i x) 0 := fun _ _ => min_le_left _ _
  have hu2 : ∀ i x, u i x ≤ R := fun _ _ => min_le_right _ _
  let c := 800 * l ^ 2 * r ^ 2 + 1
  have hcut : ∀ I ⊆ J, ∀ z : ι → ℝ, (∀ i ∈ I, 0 ≤ z i) →
      ∑ x ∈ S with (∀ i ∈ I, z i < u i x), w x ≤
        1 * exp (c * I.card - 2 * (2 * T) * ∑ i ∈ I, z i) := by
    intro I hI z hz
    rw [one_mul, show 2 * (2 * T) = 4 * T by ring]
    by_cases h : ∀ i ∈ I, z i ≤ R
    · refine le_trans ?_ (htail I hI z (fun i hi => ⟨hz i hi, h i hi⟩))
      apply sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => hw x (mem_filter.mp hx).1)
      intro x hx
      obtain ⟨hx, hxt⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨hx, fun i hi => ?_⟩
      exact (lt_max_iff.mp (lt_of_lt_of_le (hxt i hi) (hu1 i x))).resolve_right (not_lt.mpr (hz i hi))
    · push Not at h
      obtain ⟨i, hi, hzi⟩ := h
      have he : S.filter (fun x => ∀ i ∈ I, z i < u i x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        exact (not_lt.mpr hzi.le) (lt_of_lt_of_le ((mem_filter.mp hx).2 i hi) (hu2 i x))
      rw [he, sum_empty]
      exact exp_nonneg _
  have h := joint_exp_moment S w u J (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ 2 * T) hu hcut
  rw [one_mul] at h
  exact h.trans (exp_charge hr hl J.card)

/-- The joint moment is bounded with exactly the cut-off and constants of
Section 4. The hypotheses only require thresholds in the stated interval. -/
theorem joint_kernel_moment [DecidableEq ι] (S : Finset Ω) (w : Ω → ℝ)
    (Z : ι → Ω → ℝ) (J : Finset ι) {r l T : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l)
    (ht : 0 ≤ T) (hw : ∀ x ∈ S, 0 ≤ w x)
    (htail : ∀ I ⊆ J, ∀ z : ι → ℝ, (∀ i ∈ I, 0 ≤ z i ∧ z i ≤ r ^ 100) →
      ∑ x ∈ S with (∀ i ∈ I, z i < Z i x), w x ≤
        exp ((800 * l ^ 2 * r ^ 2 + 1) * I.card - 4 * T * ∑ i ∈ I, z i)) :
    ∑ x ∈ S, w x * exp (2 * T * ∑ i ∈ J, min (max (Z i x) 0) (r ^ 100)) ≤
      exp (1000 * l ^ 2 * r ^ 3 * J.card / r) := by
  exact joint_clipped S w Z J (by positivity : 0 ≤ r ^ 100) hr hl ht hw htail

/-- Rescale by the tail coefficient, then use convexity to obtain the
smaller bound 2. Thus a polynomial prefactor in the tail causes no loss. -/
theorem positive_kernel_moment (S : Finset Ω) (w Z : Ω → ℝ) {C a β : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hprob : ∑ x ∈ S, w x = 1)
    (hC : 1 ≤ C) (hb : 0 ≤ β) (hscale : 2 * (C * β) ≤ a)
    (htail : ∀ z : ℝ, 0 ≤ z → ∑ x ∈ S with z ≤ Z x, w x ≤ C * exp (-a * z)) :
    ∑ x ∈ S, w x * exp (β * max (Z x) 0) ≤ 2 := by
  have hC0 : 0 < C := by linarith
  let u := fun x => max (Z x) 0
  have h : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ S with z < u x, w x ≤ C * exp (-2 * (C * β) * z) := by
    intro z hz
    calc
      _ ≤ ∑ x ∈ S with z ≤ Z x, w x := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => hw x (mem_filter.mp hx).1)
        intro x hx
        obtain ⟨hx, hx'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, ((lt_max_iff.mp hx').resolve_right (not_lt.mpr hz)).le⟩
      _ ≤ _ := (htail z hz).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hscale]) hz)) hC0.le)
  have hm := exp_moment S w u hC0.le (by positivity : 0 ≤ C * β)
    (fun _ _ => le_max_right _ _) h
  rw [hprob] at hm
  have hcv (v : ℝ) : C * exp (β * v) ≤ exp (C * β * v) + C - 1 := by
    have hc := convexOn_exp.2 (Set.mem_univ (C * β * v)) (Set.mem_univ (0 : ℝ))
      (by positivity : 0 ≤ C⁻¹)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hC)) (by ring : C⁻¹ + (1 - C⁻¹) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
    rw [show C⁻¹ * (C * β * v) = β * v by field_simp] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hC0.le
    convert hmul using 1
    field_simp
    ring
  have hall : C * (∑ x ∈ S, w x * exp (β * u x)) ≤
      (∑ x ∈ S, w x * exp (C * β * u x)) + (C - 1) * ∑ x ∈ S, w x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    linarith only [mul_le_mul_of_nonneg_left (hcv (u x)) (hw x hx)]
  rw [hprob] at hall
  apply le_of_mul_le_mul_left _ hC0
  change C * (∑ x ∈ S, w x * exp (β * u x)) ≤ C * 2
  linarith only [hall, hm]

private theorem weighted_exp_series (S : Finset Ω) (w u : Ω → ℝ) :
    HasSum (fun n : ℕ => ∑ x ∈ S, w x * ((n.factorial : ℝ)⁻¹ * u x ^ n))
      (∑ x ∈ S, w x * exp (u x)) := by
  refine hasSum_sum (f := fun x (n : ℕ) => w x * ((n.factorial : ℝ)⁻¹ * u x ^ n))
    (a := fun x => w x * exp (u x)) ?_
  intro x _
  apply HasSum.mul_left
  rw [Real.exp_eq_exp_ℝ]
  simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (u x))

/-- Only odd moments are needed to compare the two signs of the exponential. -/
theorem neg_exp_le_exp (S : Finset Ω) (w Z : Ω → ℝ) {β : ℝ} (hb : 0 ≤ β)
    (hodd : ∀ n : ℕ, Odd n → 0 ≤ ∑ x ∈ S, w x * Z x ^ n) :
    ∑ x ∈ S, w x * exp (-(β * Z x)) ≤ ∑ x ∈ S, w x * exp (β * Z x) := by
  refine hasSum_le ?_ (weighted_exp_series S w (fun x => -(β * Z x)))
    (weighted_exp_series S w (fun x => β * Z x))
  intro n
  rcases Nat.even_or_odd n with h | h
  · simp only [h.neg_pow, le_refl]
  · simp only [h.neg_pow, mul_neg, Finset.sum_neg_distrib]
    apply neg_le_self
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
    have hpos := mul_nonneg (show 0 ≤ (n.factorial : ℝ)⁻¹ * β ^ n by positivity)
      (hodd n h)
    rw [Finset.mul_sum] at hpos
    convert hpos using 1
    apply sum_congr rfl
    intro x _
    rw [mul_pow]
    ring

/-- Two signs account for the absolute value. No assumption of symmetry of
the law is needed. -/
theorem absolute_kernel_moment (S : Finset Ω) (w Z : Ω → ℝ) {C a β : ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hprob : ∑ x ∈ S, w x = 1)
    (hC : 1 ≤ C) (hb : 0 ≤ β) (hscale : 2 * (C * β) ≤ a)
    (htail : ∀ z : ℝ, 0 ≤ z → ∑ x ∈ S with z ≤ Z x, w x ≤ C * exp (-a * z))
    (hodd : ∀ n : ℕ, Odd n → 0 ≤ ∑ x ∈ S, w x * Z x ^ n) :
    ∑ x ∈ S, w x * exp (β * |Z x|) ≤ 4 := by
  have hpos := positive_kernel_moment S w Z hw hprob hC hb hscale htail
  have hsign := neg_exp_le_exp S w Z hb hodd
  have hp : ∑ x ∈ S, w x * exp (β * Z x) ≤ 2 := by
    refine le_trans (sum_le_sum fun x hx => ?_) hpos
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (hw x hx)
  calc
    _ ≤ (∑ x ∈ S, w x * exp (-(β * Z x))) + ∑ x ∈ S, w x * exp (β * Z x) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x hx
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw x hx)
      rcases le_total 0 (Z x) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_left (exp_nonneg _)
      · rw [abs_of_nonpos h, mul_neg]
        exact le_add_of_nonneg_right (exp_nonneg _)
    _ ≤ 4 := by linarith only [hsign, hp]

/-- The kernel normalisation of Lemma 4.1 gives the required marginal bound. -/
theorem marginal (S : Finset Ω) (w Z : Ω → ℝ) {r : ℝ} (hr : 2 ≤ r)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hprob : ∑ x ∈ S, w x = 1)
    (htail : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ S with z ≤ Z x, w x ≤ r ^ 4 * exp (-z / r ^ 8))
    (hodd : ∀ n : ℕ, Odd n → 0 ≤ ∑ x ∈ S, w x * Z x ^ n) :
    ∑ x ∈ S, w x * exp (|Z x| / r ^ 34) ≤ r ^ 6 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hs : 2 * (r ^ 4 * (1 / r ^ 34)) ≤ 1 / r ^ 8 := by
    have h2 := hr.trans (le_self_pow₀ hr1 (by decide : 22 ≠ 0))
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_le_div_iff₀
      (by positivity) (by positivity), one_mul]
    convert mul_le_mul_of_nonneg_right h2 (show 0 ≤ r ^ 4 * r ^ 8 by positivity) using 1 <;> ring
  have ht : ∀ z : ℝ, 0 ≤ z →
      ∑ x ∈ S with z ≤ Z x, w x ≤ r ^ 4 * exp (-(1 / r ^ 8) * z) := by
    intro z hz
    rw [show -(1 / r ^ 8) * z = -z / r ^ 8 by ring]
    exact htail z hz
  have hm := absolute_kernel_moment S w Z hw hprob (one_le_pow₀ hr1)
    (by positivity) hs ht hodd
  have h4 : (4 : ℝ) ≤ r ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num) hr 6
    norm_num at h
    linarith
  refine le_trans (le_of_eq ?_) (hm.trans h4)
  apply sum_congr rfl
  intro x _
  rw [show (1 / r ^ 34) * |Z x| = |Z x| / r ^ 34 by ring]

/-- An elementary Schur power argument for a real weighted Gram kernel.
The weight on candidates may have either sign. -/
theorem gram_power (S : Finset Ω) (P : Finset ι) (v : ι → ℝ)
    (V : Ω → ι → ℝ) (Z : Ω → Ω → ℝ)
    (hv : ∀ i ∈ P, 0 ≤ v i)
    (hg : ∀ x ∈ S, ∀ y ∈ S, Z x y = ∑ i ∈ P, v i * V x i * V y i)
    (w : Ω → ℝ) (n : ℕ) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, w x * w y * Z x y ^ n := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    have h := sum_nonneg (s := P) fun i hi =>
      mul_nonneg (hv i hi) (ih (fun x => w x * V x i))
    refine h.trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    rw [pow_succ, hg x hx y hy]
    rw [← mul_assoc, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring

/-- The mass assigned to an ordered pair of independent uniform candidates. -/
def pairWeight (X : Finset Ω) (_ : Ω × Ω) : ℝ :=
  (X.card : ℝ)⁻¹ * (X.card : ℝ)⁻¹

theorem pairWeight_prob {X : Finset Ω} (hX : X.Nonempty) :
    ∑ p ∈ X ×ˢ X, pairWeight X p = 1 := by
  have h : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  simp [pairWeight, sum_const, card_product]
  field_simp

/-- Exponentiate the cost of a nonempty restriction in each fibre before
averaging. No lower bound on the size of a nonempty fibre is needed. -/
theorem pair_tail {X : Finset Ω} (hX : X.Nonempty) (A : Ω → Ω → Prop)
    [DecidableRel A] (d : ℝ)
    (hcost : ∀ x ∈ X, ∀ S ⊆ X, S.Nonempty → (∀ y ∈ S, A x y) →
      d ≤ log ((X.card : ℝ) / S.card)) :
    ∑ p ∈ X ×ˢ X with A p.1 p.2, pairWeight X p ≤ exp (-d) := by
  have h : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have hcard (x : Ω) (hx : x ∈ X) :
      ((X.filter (A x)).card : ℝ) ≤ exp (-d) * X.card := by
    let S := X.filter (A x)
    rcases S.eq_empty_or_nonempty with he | hs
    · change (S.card : ℝ) ≤ _
      rw [he, card_empty, Nat.cast_zero]
      positivity
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    have hc := hcost x hx S (filter_subset _ _) hs (fun _ hy => (mem_filter.mp hy).2)
    rw [log_div h.ne' hp.ne'] at hc
    change (S.card : ℝ) ≤ _
    rw [← log_le_log_iff hp (by positivity), log_mul (exp_pos _).ne' h.ne', log_exp]
    linarith
  rw [sum_filter, sum_product]
  calc
    _ ≤ ∑ _x ∈ X, (exp (-d) * X.card) * ((X.card : ℝ)⁻¹ * (X.card : ℝ)⁻¹) := by
      apply sum_le_sum
      intro x hx
      simp only [pairWeight, ← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard x hx) (by positivity)
    _ = exp (-d) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp

/-- The one-colour stopping cost follows from the height increment and
the three coarse parameter bounds. -/
theorem one_colour_cost {r z m a M : ℝ} (hr : 0 < r) (hz : 0 ≤ z)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hl : 1 / r ^ 4 ≤ m * a)
    (hc : 1 + a * z ≤ M) (hM : M ≤ r ^ 4) :
    z / r ^ 8 - 4 * log r ≤ m * log (1 + a * z) - log M := by
  have hx : 0 < 1 + a * z := by positivity
  have hlog := log_le_log (hx.trans_le hc) hM
  rw [log_pow, Nat.cast_ofNat] at hlog
  apply sub_le_sub _ hlog
  calc
    _ = (1 / r ^ 4 * z) / r ^ 4 := by field_simp
    _ ≤ (m * a * z) / (1 + a * z) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hl hz) hx (hc.trans hM)
    _ = m * (1 - (1 + a * z)⁻¹) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hx) hm

/-- For a Gram kernel the one-colour height estimate on every restriction
implies the required two-sided exponential moment. -/
theorem marginal_of_restrictions {X : Finset Ω} (hX : X.Nonempty) (P : Finset ι)
    (v : ι → ℝ) (V : Ω → ι → ℝ) (Z : Ω → Ω → ℝ)
    (hv : ∀ i ∈ P, 0 ≤ v i)
    (hg : ∀ x ∈ X, ∀ y ∈ X, Z x y = ∑ i ∈ P, v i * V x i * V y i)
    {r m a M : ℝ} (hr : 2 ≤ r) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hl : 1 / r ^ 4 ≤ m * a) (hM : M ≤ r ^ 4)
    (hmax : ∀ x ∈ X, ∀ y ∈ X, 1 + a * Z x y ≤ M)
    (hcost : ∀ x ∈ X, ∀ S ⊆ X, S.Nonempty → ∀ z : ℝ, 0 ≤ z →
      (∀ y ∈ S, z ≤ Z x y) → m * log (1 + a * z) - log M ≤ log ((X.card : ℝ) / S.card)) :
    ∑ p ∈ X ×ˢ X, pairWeight X p * exp (|Z p.1 p.2| / r ^ 34) ≤ r ^ 6 := by
  have hr0 : 0 < r := by linarith
  apply marginal (X ×ˢ X) (pairWeight X) (fun p => Z p.1 p.2) hr
    (fun _ _ => by unfold pairWeight; positivity) (pairWeight_prob hX)
  · intro z hz
    have h := pair_tail hX (fun x y => z ≤ Z x y) (z / r ^ 8 - 4 * log r)
    have he : exp (-(z / r ^ 8 - 4 * log r)) = r ^ 4 * exp (-z / r ^ 8) := by
      rw [show -(z / r ^ 8 - 4 * log r) = (↑(4 : ℕ) : ℝ) * log r + (-z / r ^ 8)
          by push_cast; ring, exp_add, exp_natCast_mul, exp_log hr0]
    rw [← he]
    apply h
    intro x hx S hS hs hy
    obtain ⟨y, hys⟩ := hs
    have hc := (add_le_add_right (mul_le_mul_of_nonneg_left (hy y hys) ha) 1).trans
      (hmax x hx y (hS hys))
    exact (one_colour_cost hr0 hz hm ha hl hc hM).trans
      (hcost x hx S hS ⟨y, hys⟩ z hz hy)
  · intro n _
    rw [sum_product]
    exact gram_power X P v V Z hv hg (fun _ => (X.card : ℝ)⁻¹) n

/-- Use a single restriction for all thresholds, then average over the
first candidate. The additive charge is paid once per chosen colour. -/
theorem joint_of_restrictions [DecidableEq ι] {X : Finset Ω} (hX : X.Nonempty)
    (Z : ι → Ω → Ω → ℝ) (J : Finset ι) {r l T : ℝ}
    (hr : 1 ≤ r) (hl : 1 ≤ l) (ht : 0 ≤ T)
    (hcost : ∀ x ∈ X, ∀ S ⊆ X, S.Nonempty → ∀ I ⊆ J, ∀ z : ι → ℝ,
      (∀ i ∈ I, 0 ≤ z i ∧ z i ≤ r ^ 100) → (∀ y ∈ S, ∀ i ∈ I, z i < Z i x y) →
        4 * T * (∑ i ∈ I, z i) - (800 * l ^ 2 * r ^ 2 + 1) * I.card ≤
          log ((X.card : ℝ) / S.card)) :
    ∑ p ∈ X ×ˢ X, pairWeight X p *
      exp (2 * T * ∑ i ∈ J, min (max (Z i p.1 p.2) 0) (r ^ 100)) ≤
        exp (1000 * l ^ 2 * r ^ 3 * J.card / r) := by
  apply joint_kernel_moment (X ×ˢ X) (pairWeight X) (fun i p => Z i p.1 p.2)
    J hr hl ht (fun _ _ => by unfold pairWeight; positivity)
  intro I hI z hz
  rw [← neg_sub]
  exact pair_tail hX (fun x y => ∀ i ∈ I, z i < Z i x y) _
    (fun x hx S hS hs => hcost x hx S hS hs I hI z hz)

/-- Rewrite the pair sum in the form used by the uniform selection argument. -/
theorem pair_expectation (X : Finset Ω) (f : Ω → Ω → ℝ) :
    ∑ p ∈ X ×ˢ X, pairWeight X p * f p.1 p.2 =
      (∑ x ∈ X, ∑ y ∈ X, f x y) / (X.card : ℝ)^2 := by
  rw [sum_product]
  simp only [pairWeight, ← mul_sum]
  rw [div_eq_mul_inv, sq, mul_inv, mul_comm]

/-- A terminal colour has zero kernel. It is omitted from the restriction
cost, but can be retained in the statement of the joint exponential bound. -/
theorem joint_active [DecidableEq ι] {X : Finset Ω} (hX : X.Nonempty)
    (Z : ι → Ω → Ω → ℝ) (A J : Finset ι) {r l T : ℝ}
    (hr : 1 ≤ r) (hl : 1 ≤ l) (ht : 0 ≤ T)
    (hterm : ∀ i ∉ A, ∀ x ∈ X, ∀ y ∈ X, Z i x y = 0)
    (hcost : ∀ x ∈ X, ∀ S ⊆ X, S.Nonempty → ∀ I ⊆ A, ∀ z : ι → ℝ,
      (∀ i ∈ I, 0 ≤ z i ∧ z i ≤ r ^ 100) → (∀ y ∈ S, ∀ i ∈ I, z i < Z i x y) →
        4 * T * (∑ i ∈ I, z i) - (800 * l ^ 2 * r ^ 2 + 1) * I.card ≤
          log ((X.card : ℝ) / S.card)) :
    (∑ x ∈ X, ∑ y ∈ X, exp (2 * T * ∑ i ∈ J, min (max (Z i x y) 0) (r ^ 100))) /
      (X.card : ℝ) ^ 2 ≤ exp (1000 * l ^ 2 * r ^ 3 * J.card / r) := by
  rw [← pair_expectation]
  apply joint_of_restrictions hX Z J hr hl ht
  intro x hx S hS hs I _ z hz hy
  refine hcost x hx S hS hs I ?_ z hz hy
  intro i hi
  by_contra hn
  obtain ⟨y, hys⟩ := hs
  have h := hy y hys i hi
  rw [hterm i hn x hx y (hS hys)] at h
  exact (not_lt.mpr (hz i hi).1) h

/-- The marginal analogue, with no restriction hypothesis for a zero kernel. -/
theorem marginal_active {X : Finset Ω} (hX : X.Nonempty) (P : Finset ι)
    (v : ι → ℝ) (V : Ω → ι → ℝ) (Z : Ω → Ω → ℝ)
    (hv : ∀ i ∈ P, 0 ≤ v i)
    (hg : ∀ x ∈ X, ∀ y ∈ X, Z x y = ∑ i ∈ P, v i * V x i * V y i)
    {r : ℝ} (hr : 2 ≤ r)
    (h : (∀ x ∈ X, ∀ y ∈ X, Z x y = 0) ∨
      ∃ m a M : ℝ, 0 ≤ m ∧ 0 ≤ a ∧ 1 / r ^ 4 ≤ m * a ∧ M ≤ r ^ 4 ∧
        (∀ x ∈ X, ∀ y ∈ X, 1 + a * Z x y ≤ M) ∧
        (∀ x ∈ X, ∀ S ⊆ X, S.Nonempty → ∀ z : ℝ, 0 ≤ z →
          (∀ y ∈ S, z ≤ Z x y) →
            m * log (1 + a * z) - log M ≤ log ((X.card : ℝ) / S.card))) :
    (∑ x ∈ X, ∑ y ∈ X, exp (|Z x y| / r ^ 34)) / (X.card : ℝ)^2 ≤ r ^ 6 := by
  rw [← pair_expectation]
  rcases h with ht | ⟨m, a, M, hm, ha, hl, hM, hmax, hc⟩
  · refine le_trans (le_of_eq ?_) (one_le_pow₀ (by linarith : 1 ≤ r))
    rw [← pairWeight_prob hX]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    simp only [ht p.1 hx p.2 hy, abs_zero, zero_div, exp_zero, mul_one]
  · exact marginal_of_restrictions hX P v V Z hv hg hr hm ha hl hM hmax hc

end MR.Tails
end
end

/-! # Kernel -/
section
/-!
# From restriction inequalities to the selection hypotheses

The local data at a feasible unfinished configuration consist of page
statistics, numerical bounds and a comparison with a mixture on each
restriction. The proof uses the single stability inequality from the
maximisation step. It derives joint, marginal and rectangle estimates
for the same kernel, with the uniform measure on the candidate set.
-/

noncomputable section
namespace MR.Kernel
open Finset Real MR.Maximum MR.Selection

variable {r K : ℕ} {d : Data r} {lam : ℝ}
  {Q : Spines r} {X S : Finset ℕ} {i : Fin r}

structure Parameters (d : Data r) (K : ℕ) (lam : ℝ) : Prop where
  hr : 100 ≤ (r : ℝ)
  hK : (r : ℝ)^1000 ≤ K
  hl : 1 ≤ lam
  time : d.T = lam * r
  scale : 8 * d.T ≤ (r : ℝ)^2

/-- Local page statistics in one active colour. A restriction leaves the
spine unchanged, so H is a function of the candidate set alone. -/
structure Active (d : Data r) (K : ℕ) (lam : ℝ) (Q : Spines r)
    (X : Finset ℕ) (i : Fin r) where
  Y : Finset ℕ
  ν : ℕ → ℝ
  C : ℕ → ℕ → ℝ
  m : ℕ
  M : ℝ
  a : ℝ
  α : ℝ
  H : Finset ℕ → ℝ
  νpos : ∀ y, 0 ≤ ν y
  νsum : ∑ y ∈ Y, ν y = 1
  Cpos : ∀ x ∈ X, ∀ y, 0 ≤ C x y
  Cmean : ∀ x ∈ X, Rectangle.E Y ν (C x) = 1
  high : ∀ x ∈ X, Rectangle.E Y ν (fun y => C x y ^ m) ≤ M ^ (m-1)
  kernel : ∀ x ∈ X, ∀ y ∈ X, d.Z Q X i x y = Rectangle.kernel Y ν C α x y
  order : 2 ≤ m
  mlo : (K : ℝ) / (r : ℝ)^3 ≤ m
  mhi : m ≤ d.t i
  thi : d.t i ≤ K
  Mlo : 1 ≤ M
  Mhi : M ≤ (r : ℝ)^4
  alo : (K : ℝ) / (r : ℝ)^3 ≤ a
  ahi : a ≤ weight d i
  alpha : α = 1 / (2 * (d.t i : ℝ) * (m : ℝ) * Scale.slope a (weight d i) (H X))
  charge : weight d i / a * log M ≤ 800 * lam^2 * (r : ℝ)^2
  scaled : ∀ S ⊆ X, S.Nonempty → d.F i (Q i) S = Scale.f a (weight d i) (H S)
  mono : ∀ S ⊆ X, S.Nonempty → H X ≤ H S
  mixture : ∀ S ⊆ X, S.Nonempty → ∃ μ : ℕ → ℝ, (∀ x ∈ S, 0 ≤ μ x) ∧
    (∑ x ∈ S, μ x = 1) ∧
    Rectangle.E Y ν (fun y => Rectangle.mix S μ C y ^ m) ≤ exp (H S - H X)

/-- A terminal colour needs no law on its pages. -/
def Local (d : Data r) (K : ℕ) (lam : ℝ) (Q : Spines r) (X : Finset ℕ) : Prop :=
  ∀ i, (∀ x ∈ X, ∀ y ∈ X, d.Z Q X i x y = 0) ∨ Nonempty (Active d K lam Q X i)

namespace Active

variable (p : Active d K lam Q X i) (u : Parameters d K lam)

include p in
theorem tpos : (0 : ℝ) < d.t i := by
  exact_mod_cast (show 0 < d.t i by have := p.mhi; have := p.order; omega)

include p in
theorem thi_real : (d.t i : ℝ) ≤ K := by exact_mod_cast p.thi

theorem mhi_real : (p.m : ℝ) ≤ K := by exact_mod_cast p.mhi.trans p.thi

include u in
theorem apos : 0 < p.a := by
  have hr : 0 < (r : ℝ) := by linarith [u.hr]
  have hk : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) u.hK
  exact lt_of_lt_of_le (by positivity) p.alo

include u in
theorem normal :
    1 / ((r : ℝ)^4 * K) ≤ p.α ∧ 1 / (r : ℝ)^4 ≤ (p.m : ℝ) * p.α := by
  have hn := Scale.normalize (by linarith [u.hr] : 32 ≤ (r : ℝ)) p.tpos p.thi_real
    p.mlo p.mhi_real p.alo p.ahi (show weight d i = 8 * d.T * d.t i by rfl)
    u.scale p.alpha
  rw [← div_div]
  exact ⟨hn.2.2.1, hn.2.2.2.2⟩

include u in
theorem alpha_pos : 0 < p.α := by
  have hr : 0 < (r : ℝ) := by linarith [u.hr]
  have hk : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity) u.hK
  exact lt_of_lt_of_le (by positivity) (p.normal u).1

/-- The centred Gram representation follows from the two mean-one identities. -/
theorem centered (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) :
    d.Z Q X i x y = (∑ j ∈ p.Y, p.ν j * (p.C x j - 1) * (p.C y j - 1)) / p.α := by
  rw [p.kernel x hx y hy, Rectangle.kernel]
  congr 1
  have he : (∑ j ∈ p.Y, p.ν j * (p.C x j - 1) * (p.C y j - 1)) =
      ∑ j ∈ p.Y, (p.ν j * (p.C x j * p.C y j) - p.ν j * p.C x j -
        p.ν j * p.C y j + p.ν j) := by
    apply sum_congr rfl
    intro j _
    ring
  have h1 := p.Cmean x hx
  have h2 := p.Cmean y hy
  unfold Rectangle.E at h1 h2 ⊢
  rw [he, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, p.νsum, h1, h2]
  ring

theorem Mpos : 0 < p.M := zero_lt_one.trans_le p.Mlo

include u in
theorem corr {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) :
    1 + p.α * d.Z Q X i x y = Rectangle.E p.Y p.ν (fun j => p.C x j * p.C y j) := by
  rw [p.kernel x hx y hy, Rectangle.kernel, mul_div_cancel₀ _ (p.alpha_pos u).ne']
  ring

theorem mixed {x : ℕ} (hx : x ∈ X) {g : ℕ → ℝ} (hg : ∀ y, 0 ≤ g y) :
    Rectangle.E p.Y p.ν (fun y => p.C x y * g y) ^ p.m ≤
      p.M * Rectangle.E p.Y p.ν (fun y => g y ^ p.m) := by
  have h := Page.mixed_moment_bound p.Y p.order p.νpos (p.Cpos x hx) hg
    (p.Cmean x hx) p.Mpos.le (p.high x hx)
  simpa only [Rectangle.E, mul_assoc] using h

include u in
theorem corr_upper (x : ℕ) (hx : x ∈ X) (y : ℕ) (hy : y ∈ X) :
    1 + p.α * d.Z Q X i x y ≤ p.M := by
  rw [p.corr u hx hy]
  apply le_of_pow_le_pow_left₀ (by have := p.order; omega : p.m ≠ 0) p.Mpos.le
  refine (p.mixed hx (p.Cpos y hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left (p.high y hy) p.Mpos.le).trans ?_
  rw [← pow_succ', Nat.sub_add_cancel (by have := p.order; omega : 1 ≤ p.m)]

include u in
/-- Every mixture supported on a threshold event has large inner product.
For the mixture in the restriction comparison, this forces a height gain. -/
theorem large {x : ℕ} (hx : x ∈ X) (hs : S ⊆ X) (hn : S.Nonempty)
    {z : ℝ} (hz : 0 ≤ z) (hZ : ∀ y ∈ S, z ≤ d.Z Q X i x y) :
    (p.m : ℝ) * log (1 + p.α * z) - log p.M ≤ p.H S - p.H X := by
  obtain ⟨μ, hμ, hμ1, hμm⟩ := p.mixture S hs hn
  have hα := p.alpha_pos u
  have hcorr (y : ℕ) (hy : y ∈ S) :
      1 + p.α * z ≤ Rectangle.E p.Y p.ν (fun j => p.C y j * p.C x j) := by
    simp_rw [mul_comm (p.C y _)]
    rw [← p.corr u hx (hs hy)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hZ y hy) hα.le) _
  have hmix : ∀ j, 0 ≤ Rectangle.mix S μ p.C j := fun j =>
    sum_nonneg fun y hy => mul_nonneg (hμ y hy) (p.Cpos y (hs hy) j)
  have hm := Rectangle.mix_test hμ hμ1 hcorr
  simp_rw [mul_comm (Rectangle.mix S μ p.C _)] at hm
  have hpos : 0 < 1 + p.α * z := by positivity
  have hb := (pow_le_pow_left₀ hpos.le hm p.m).trans
    ((p.mixed hx hmix).trans (mul_le_mul_of_nonneg_left hμm p.Mpos.le))
  have he := log_le_log (pow_pos hpos _) hb
  rw [log_pow, log_mul p.Mpos.ne' (exp_pos _).ne', log_exp] at he
  linarith only [he]

include u in
theorem increment (hs : S ⊆ X) (hn : S.Nonempty) :
    p.H S - p.H X ≤ weight d i * (d.F i (Q i) S - d.F i (Q i) X) := by
  rw [p.scaled S hs hn, p.scaled X Subset.rfl (hn.mono hs)]
  exact Scale.increment (p.apos u) p.ahi (p.mono S hs hn)

include p u in
theorem joint_increment {x : ℕ} (hx : x ∈ X) (hs : S ⊆ X) (hn : S.Nonempty)
    {z : ℝ} (hz : 0 ≤ z) (hcap : z ≤ (r : ℝ)^100)
    (hZ : ∀ y ∈ S, z ≤ d.Z Q X i x y) :
    4 * d.T * z - 800 * lam^2 * (r : ℝ)^2 - 1 ≤
      weight d i * (d.F i (Q i) S - d.F i (Q i) X) := by
  have hr : 32 ≤ (r : ℝ) := by linarith [u.hr]
  have hK : (r : ℝ)^230 ≤ K :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ (r : ℝ)) (by decide : 230 ≤ 1000)).trans u.hK
  have hm : 1 ≤ (p.m : ℝ) := by
    exact_mod_cast (show 1 ≤ p.m by have := p.order; omega)
  have h := Scale.moves hr hK p.tpos p.thi_real p.mlo hm p.mhi_real p.alo p.ahi
    (show weight d i = 8 * d.T * d.t i by rfl) u.scale p.alpha hz hcap
    (log_nonneg p.Mlo) p.charge
  rw [p.scaled S hs hn, p.scaled X Subset.rfl (hn.mono hs)]
  exact h.2 (p.H S) (p.mono S hs hn) (p.large u hx hs hn hz hZ)

end Active

/-- Use the nonnegativity of every coordinate gain before discarding
any terms from the maximiser's restriction inequality. -/
theorem nonnegative (hb : Bounds d) (hf : Feasible d Q X) (hs : S ⊆ X)
    (hn : S.Nonempty) (i : Fin r) :
    0 ≤ weight d i * (d.F i (Q i) S - d.F i (Q i) X) := by
  have ht := hb.positive
  exact mul_nonneg (by unfold weight; positivity)
    (sub_nonneg.mpr (hb.restrict Q X hf S hs hn i))

theorem height_cost (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X)
    (p : Active d K lam Q X i) (hs : S ⊆ X) (hn : S.Nonempty) :
    p.H S - p.H X ≤ log ((X.card : ℝ) / S.card) := by
  refine (p.increment u hs hn).trans (le_trans ?_ (hst S hs hn))
  exact single_le_sum (fun j _ => nonnegative hb hf hs hn j) (mem_univ i)

theorem mixture_cost (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X)
    (p : Active d K lam Q X i) :
    Rectangle.RestrictionBound X p.Y p.ν p.C p.m := by
  intro S hs hn
  obtain ⟨μ, hμ, h1, h⟩ := p.mixture S hs hn
  have hX : 0 < (X.card : ℝ) := Nat.cast_pos.mpr hf.nonempty.card_pos
  have hS : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hn.card_pos
  refine ⟨μ, hμ, h1, h.trans ?_⟩
  simpa only [exp_log (div_pos hX hS)] using
    exp_le_exp.mpr (height_cost u hb hf hst p hs hn)

/-- Express every coordinate on X in Euclidean form. A zero coordinate can
be represented in dimension zero. -/
theorem features (u : Parameters d K lam) (hl : Local d K lam Q X) (i : Fin r) :
    ∃ n : ℕ, ∃ V : ℕ → Fin n → ℝ, ∀ x ∈ X, ∀ y ∈ X,
      d.Z Q X i x y = ∑ j, V x j * V y j := by
  rcases hl i with hz | hp
  · refine ⟨0, fun _ _ => 0, fun x hx y hy => ?_⟩
    simp [hz x hx y hy]
  · obtain ⟨p⟩ := hp
    obtain ⟨n, V, hV⟩ := page_gram p.Y p.ν p.C (p.alpha_pos u) (fun j _ => p.νpos j)
    exact ⟨n, V, fun x hx y hy => (p.centered x hx y hy).trans (hV x y)⟩

theorem gram (u : Parameters d K lam) (hl : Local d K lam Q X) :
    Gram (restrictKernel d Q X) := by
  intro i
  obtain ⟨n, V, hV⟩ := features u hl i
  exact ⟨n, fun x => V x, fun x y => hV x x.property y y.property⟩

theorem marginal (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X) (hl : Local d K lam Q X) (i : Fin r) :
    pairMean (uniform X) (fun x y =>
      exp (|restrictKernel d Q X i x y| / (r : ℝ)^34)) ≤ (r : ℝ)^6 := by
  obtain ⟨n, V, hV⟩ := features u hl i
  have hg : ∀ x ∈ X, ∀ y ∈ X, d.Z Q X i x y =
      ∑ k ∈ (univ : Finset (Fin n)), (1 : ℝ) * V x k * V y k := by
    simpa only [one_mul] using hV
  unfold restrictKernel
  rw [uniform_mean X (fun x y => exp (|d.Z Q X i x y| / (r : ℝ)^34))]
  apply Tails.marginal_active hf.nonempty univ (fun _ => 1) V (d.Z Q X i)
    (fun _ _ => zero_le_one) hg (by linarith [u.hr])
  rcases hl i with ht | hp
  · exact Or.inl ht
  · obtain ⟨p⟩ := hp
    refine Or.inr ⟨p.m, p.α, p.M, by positivity, (p.alpha_pos u).le, (p.normal u).2,
      p.Mhi, p.corr_upper u, ?_⟩
    intro x hx S hs hn z hz hZ
    exact (p.large u hx hs hn hz hZ).trans (height_cost u hb hf hst p hs hn)

/-- All contributing coordinates are charged to the same candidate set S. -/
theorem common_cost (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X) (hl : Local d K lam Q X)
    {x : ℕ} (hx : x ∈ X) (hs : S ⊆ X) (hn : S.Nonempty)
    (I : Finset (Fin r)) (z : Fin r → ℝ)
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ (r : ℝ)^100)
    (hZ : ∀ y ∈ S, ∀ i ∈ I, z i < d.Z Q X i x y) :
    4 * d.T * (∑ i ∈ I, z i) - (800 * lam^2 * (r : ℝ)^2 + 1) * I.card ≤
      log ((X.card : ℝ) / S.card) := by
  calc
    _ = ∑ i ∈ I, (4 * d.T * z i - 800 * lam^2 * (r : ℝ)^2 - 1) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const]
      simp only [nsmul_eq_mul]
      ring
    _ ≤ ∑ i ∈ I, weight d i * (d.F i (Q i) S - d.F i (Q i) X) := by
      apply sum_le_sum
      intro i hi
      rcases hl i with ht | hp
      · obtain ⟨y, hy⟩ := hn
        have h := hZ y hy i hi
        rw [ht x hx y (hs hy)] at h
        exact False.elim ((not_lt.mpr (hz i hi).1) h)
      · obtain ⟨p⟩ := hp
        exact p.joint_increment u hx hs hn (hz i hi).1 (hz i hi).2
          (fun y hy => (hZ y hy i hi).le)
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun i _ _ => nonnegative hb hf hs hn i)).trans (hst S hs hn)

theorem exponential (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X) (hl : Local d K lam Q X)
    (J : Finset (Fin r)) :
    pairMean (uniform X) (fun x y =>
      exp (2 * (lam * r) * ∑ i ∈ J, clipped r (restrictKernel d Q X i x y))) ≤
        exp (L r lam * J.card / r) := by
  have ht := hb.positive
  unfold restrictKernel
  rw [← u.time, uniform_mean X (fun x y =>
    exp (2 * d.T * ∑ i ∈ J, clipped r (d.Z Q X i x y)))]
  rw [← Tails.pair_expectation]
  apply Tails.joint_of_restrictions hf.nonempty (d.Z Q X) J (by linarith [u.hr]) u.hl ht.le
  exact fun _ hx _ hs hn I _ z => common_cost u hb hf hst hl hx hs hn I z

/-- View a cell of the finite subtype as a subset of the original vertices. -/
def vertices (A : Finset ↥X) : Finset ℕ :=
  A.map (Function.Embedding.subtype (fun n => n ∈ X))

theorem cell (hX : X.Nonempty) (A : Finset ↥X)
    (h : cutMass K ≤ ∑ x ∈ A, uniform X x) :
    (vertices A).Nonempty ∧ vertices A ⊆ X ∧
    (X.card : ℝ) * exp (-((K : ℝ)^(1/8 : ℝ))) ≤ (vertices A).card := by
  have hX' : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  have ha : (X.card : ℝ) * exp (-((K : ℝ)^(1/8 : ℝ))) ≤ (vertices A).card := by
    simp only [uniform, cutMass, sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h
    rw [vertices, card_map, mul_comm]
    exact (le_div_iff₀ hX').mp h
  refine ⟨card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) ha)), ?_, ha⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact y.property

theorem uniform_rectangle (hX : X.Nonempty) (A B : Finset ↥X) (f : ℕ → ℕ → ℝ) :
    rectangleMean (uniform X) A B (fun x y => f x y) =
      Rectangle.avg (vertices A) (fun x => Rectangle.avg (vertices B) (f x)) := by
  have hX' : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hX
  simp only [rectangleMean, uniform, Rectangle.avg, vertices, sum_map, card_map,
    Function.Embedding.coe_subtype, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]
  rw [div_div]
  field_simp

private theorem avg_congr {A B : Finset ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, f x y = g x y) :
    Rectangle.avg A (fun x => Rectangle.avg B (f x)) =
      Rectangle.avg A (fun x => Rectangle.avg B (g x)) := by
  unfold Rectangle.avg
  congr 1
  apply sum_congr rfl
  intro x hx
  exact congrArg (fun a : ℝ => a / B.card) (sum_congr rfl (h x hx))

/-- The same mixtures control cell rectangles. Here the cell sets are
subsets of the candidate subtype, while the page laws are still on ℕ. -/
theorem rectangle (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X) (hl : Local d K lam Q X)
    (A B : Finset ↥X) (hA : cutMass K ≤ ∑ x ∈ A, uniform X x)
    (hB : cutMass K ≤ ∑ y ∈ B, uniform X y) (i : Fin r) :
    -(1 / 10^5 : ℝ) ≤ rectangleMean (uniform X) A B (restrictKernel d Q X i) := by
  obtain ⟨han, hax, hasz⟩ := cell hf.nonempty A hA
  obtain ⟨hbn, hbx, hbsz⟩ := cell hf.nonempty B hB
  unfold restrictKernel
  rw [uniform_rectangle hf.nonempty A B (d.Z Q X i)]
  rcases hl i with ht | hp
  · rw [avg_congr (A := vertices A) (B := vertices B) (f := d.Z Q X i)
      (g := fun _ _ => 0) (fun x hx y hy => ht x (hax hx) y (hbx hy))]
    norm_num [Rectangle.avg]
  · obtain ⟨p⟩ := hp
    have hcm : ∀ x ∈ X, Rectangle.E p.Y p.ν (fun y => p.C x y ^ p.m) ≤
        ((r : ℝ)^4)^p.m := fun x hx =>
      (p.high x hx).trans ((pow_le_pow_right₀ p.Mlo (Nat.sub_le p.m 1)).trans
        (pow_le_pow_left₀ p.Mpos.le p.Mhi p.m))
    rw [avg_congr (A := vertices A) (B := vertices B) (f := d.Z Q X i)
      (g := Rectangle.kernel p.Y p.ν p.C p.α)
      (fun x hx y hy => p.kernel x (hax hx) y (hbx hy))]
    have h := Rectangle.rectangle_of_restriction u.hr u.hK p.order p.mlo (p.normal u).1
      (fun j _ => p.νpos j) p.νsum (fun x hx y _ => p.Cpos x hx y) p.Cmean
      hcm (mixture_cost u hb hf hst p) han hax hasz hbn hbx hbsz
    norm_num
    exact h

theorem hypotheses (u : Parameters d K lam) (hb : Bounds d)
    (hf : Feasible d Q X) (hst : Stable d Q X) (hl : Local d K lam Q X) :
    Hypotheses K lam (uniform X) (restrictKernel d Q X) :=
  ⟨gram u hl, marginal u hb hf hst hl, fun J _ => exponential u hb hf hst hl J,
    rectangle u hb hf hst hl⟩

/-- The required kernel hypotheses now follow from local page data at
every feasible unfinished configuration and the maximality comparison. -/
theorem kernelInput (u : Parameters d K lam) (hb : Bounds d)
    (hl : ∀ Q X, Feasible d Q X → Unfinished d Q → Local d K lam Q X) :
    Selection.KernelInput d K lam :=
  ⟨u.time, fun Q X hf hu hs => hypotheses u hb hf hs (hl Q X hf hu)⟩

end MR.Kernel
end
end

/-! # Stability -/
section
/-! ## Restricting a finite page model on stable configurations

Use the old minimizer to define the page profiles. A new minimizing
law on a subset supplies a test mixture of those same profiles. -/

noncomputable section
namespace MR.Stability
open Finset Maximum

variable {r : ℕ} {χ : ℕ → ℕ → Fin r} {X S P : Finset ℕ}
  {i : Fin r} {m : ℕ}

section Mixture
variable [Nonempty X] (u : Page.Minimum (incidence χ i X) P m)

/-- On the ambient vertex type, extend the profile by zero outside X. -/
def profile (x y : ℕ) := if hx : x ∈ X then u.C ⟨x,hx⟩ y else 0

theorem profile_eq (x : X) : profile u x = u.C x := by
  funext y
  simp [profile, x.property]

/-- The selected law lives on the subtype S. We extend it by zero and
convert its expectation into a finite sum over the ambient vertex set. -/
theorem mixture (hm : 2 ≤ m) (hp : 0 < Page.F (incidence χ i X) P m)
    (hS : S ⊆ X) (hn : S.Nonempty) :
    let _ := hn.to_subtype
    ∃ μ : ℕ → ℝ, (∀ x ∈ S, 0 ≤ μ x) ∧ (∑ x ∈ S, μ x = 1) ∧
      Page.F (incidence χ i X) P m * Rectangle.E P u.ν
        (fun y => Rectangle.mix S μ (profile u) y ^ m) ≤
          Page.F (incidence χ i S) P m := by
  let _ := hn.to_subtype
  let ι : S → X := fun s => ⟨s,hS s.property⟩
  let v := Page.minimizer (incidence χ i S) P m
  let μ := fun x => if h : x ∈ S then v.μ ⟨x,h⟩ else 0
  have hμ (x : S) : μ x = v.μ x := by simp [μ, x.property]
  refine ⟨μ, fun x hx => ?_, ?_, ?_⟩
  · rw [show μ x = _ from hμ ⟨x,hx⟩]
    exact v.law.1 _
  · rw [← sum_coe_sort]
    simpa only [hμ] using (show ∑ x : S, v.μ x = 1 from v.law.2)
  have he (y : ℕ) : Rectangle.mix S μ (profile u) y = u.G ι v.μ y := by
    unfold Rectangle.mix
    rw [← sum_coe_sort]
    refine sum_congr rfl fun x _ => ?_
    rw [hμ, show profile u x = u.C (ι x) from profile_eq u (ι x)]
    rfl
  simp_rw [he]
  exact u.restriction_comparison (incidence_indicator χ i X) hm hp ι v.law

end Mixture

open Model Model.Params
variable {p : Params r} {Q : Spines r} {K : ℕ} {lam : ℝ}

/-- These are estimates on the original graph, before minimization. -/
structure Comparison (p : Params r) (lam : ℝ) where
  M : Fin r → ℝ
  symm : SymmetricColour p.χ
  Mlo : ∀ i, p.t i ≤ p.b i → 1 ≤ M i
  Mhi : ∀ i, p.t i ≤ p.b i → M i ≤ (r : ℝ)^4
  charge : ∀ i, p.t i ≤ p.b i →
    weight p.data i / p.a i * Real.log (M i) ≤ 800 * lam^2 * (r : ℝ)^2
  envelope : ∀ i, p.t i ≤ p.b i → ∀ A ⊆ p.X₀, Mono p.χ i A →
    A.card ≤ p.t i →
    ((common p.χ p.W i A).card : ℝ) ≤ p.q i * M i ^ (p.t i - A.card)

/-- The row count uses the page set of the enlarged spine. Taking a
restriction alone does not alter this page set. -/
theorem row_bound (hc : Comparison p lam) (hf : Feasible p.data Q X)
    (hi : p.t i ≤ p.b i) [Nonempty X] (x : X) :
    ((Page.neighbors (incidence p.χ i X) (p.Y Q i) x).card : ℝ) ≤
      Page.F (incidence p.χ i X) (p.Y Q i) (p.m Q i) * hc.M i ^ (p.m Q i - 1) := by
  obtain ⟨hsub, hm, _, hd, hj⟩ := hf.pages i
  have hA : insert (x : ℕ) (Q i) ⊆ p.X₀ := insert_subset (hf.subset x.property) hsub
  have hmono : Mono p.χ i (insert (x : ℕ) (Q i)) := by
    intro y hy z hz hne
    rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
    · exact (hne rfl).elim
    · rw [hc.symm]
      exact hj z hz x x.property
    · exact hj y hy x x.property
    · exact hm y hy z hz hne
  have hjx := card_insert_of_notMem (disjoint_right.mp hd x.property)
  have hroom : (insert (x : ℕ) (Q i)).card ≤ p.t i := by rw [hjx]; exact hf.room i
  have hpages := hc.envelope i hi _ hA hmono hroom
  have hq := p.pageModel.count_exceeds hf.nonempty hi (PageModel.feasible_pos hf i)
  rw [q_eq hi, pageCount_eq] at hq
  rw [hjx, ← Nat.sub_sub] at hpages
  unfold Params.Y
  rw [neighbors_eq_common]
  exact hpages.trans (mul_le_mul_of_nonneg_right hq.le
    (pow_nonneg (zero_le_one.trans (hc.Mlo i hi)) _))

theorem height_monotone (hf : Feasible p.data Q X) (hi : p.t i ≤ p.b i)
    (hS : S ⊆ X) (hn : S.Nonempty) : p.H Q X i ≤ p.H Q S i := by
  have hq := p.pageModel.count_exceeds hf.nonempty hi (PageModel.feasible_pos hf i)
  rw [q_eq hi] at hq
  have hp := p.qpos i hi
  exact Real.log_le_log (div_pos (hp.trans hq) hp)
    (div_le_div_of_nonneg_right (pageCount_mono hS hn) hp.le)

/-- The change of reference measure cancels the common reference count. -/
theorem height_mixture (hf : Feasible p.data Q X) (hu : Unfinished p.data Q)
    (hi : p.t i ≤ p.b i) [Nonempty X] (hS : S ⊆ X) (hn : S.Nonempty) :
    let u := p.minimum Q X i
    ∃ μ : ℕ → ℝ, (∀ x ∈ S, 0 ≤ μ x) ∧ (∑ x ∈ S, μ x = 1) ∧
      Rectangle.E (p.Y Q i) u.ν (fun y => Rectangle.mix S μ (profile u) y ^ (p.m Q i)) ≤
        Real.exp (p.H Q S i - p.H Q X i) := by
  let _ := hn.to_subtype
  have hF := F_pos hf hi
  have hq := p.qpos i hi
  obtain ⟨μ, hμ, hμ1, he⟩ := mixture (p.minimum Q X i) (remaining hu i) hF hS hn
  have hl : 0 < Page.F (incidence p.χ i S) (p.Y Q i) (p.m Q i) :=
    hF.trans_le (Page.restrict_mono (A := incidence p.χ i X) (fun y : S => ⟨y,hS y.property⟩))
  refine ⟨μ, hμ, hμ1, ?_⟩
  rw [p.H_eq, p.H_eq, Page.height, Page.height, Real.exp_sub,
    Real.exp_log (div_pos hl hq), Real.exp_log (div_pos hF hq), div_div_div_cancel_right₀ hq.ne']
  rw [le_div_iff₀ hF, mul_comm]
  exact he

/-- The same law gives the direct one-colour restriction inequality for
an arbitrary old row, whether or not the row survives the restriction. -/
theorem height_restriction (hc : Comparison p lam) (hf : Feasible p.data Q X)
    (hu : Unfinished p.data Q) (hi : p.t i ≤ p.b i)
    {x : ℕ} (hx : x ∈ X) (hS : S ⊆ X) (hn : S.Nonempty)
    {z : ℝ} (hz : 0 ≤ z) (hz' : ∀ y ∈ S, z ≤ p.data.Z Q X i x y) :
    p.m Q i * Real.log (1+p.α Q X i*z) - Real.log (hc.M i) ≤
      p.H Q S i - p.H Q X i := by
  let _ := hf.nonempty.to_subtype
  let _ := hn.to_subtype
  let ι : S → X := fun y => ⟨y, hS y.property⟩
  let x₀ : X := ⟨x,hx⟩
  have hker : ∀ y : S, z ≤ (p.minimum Q X i).Z (p.α Q X i) x₀ (ι y) := by
    intro y
    rw [← kernel_eq hi Q x₀ (ι y)]
    exact hz' y y.property
  rw [p.H_eq, p.H_eq]
  exact (p.minimum Q X i).height_restriction (incidence_indicator p.χ i X)
    (remaining hu i) (F_pos hf hi) (p.qpos i hi) (α_pos hf hi) hz
    (one_pos.trans_le (hc.Mlo i hi)) x₀ ι hker (row_bound hc hf hi x₀)

/-- All local data for an active colour come from the minimizer on X and
the same family of heights on its subsets. -/
theorem activeData (hn : p.Numerics (K : ℝ)) (hc : Comparison p lam)
    (hf : Feasible p.data Q X) (hu : Unfinished p.data Q) (hi : p.t i ≤ p.b i) :
    Nonempty (Kernel.Active p.data K lam Q X i) := by
  let _ := hf.nonempty.to_subtype
  let u := p.minimum Q X i
  have ha := incidence_indicator p.χ i X
  have hp := F_pos hf hi
  have hm := remaining hu i
  refine ⟨{
    Y := p.Y Q i
    ν := u.ν
    C := profile u
    m := p.m Q i
    M := hc.M i
    a := p.a i
    α := p.α Q X i
    H := fun S => p.H Q S i
    νpos := u.ν_nonneg ha hp
    νsum := u.ν_sum hp
    Cpos := ?_
    Cmean := ?_
    high := ?_
    kernel := ?_
    order := hm
    mlo := hn.hm Q X hf hu i hi
    mhi := Nat.sub_le _ _
    thi := by exact_mod_cast hn.ht i hi
    Mlo := hc.Mlo i hi
    Mhi := hc.Mhi i hi
    alo := hn.ha i hi
    ahi := p.aw i hi
    alpha := rfl
    charge := hc.charge i hi
    scaled := fun S _ _ => F_eq hi Q S
    mono := fun _ hs hne => height_monotone hf hi hs hne
    mixture := fun _ hs hne => height_mixture hf hu hi hs hne
  }⟩
  · intro x hx
    rw [show profile u x = _ from profile_eq u ⟨x,hx⟩]
    exact u.c_nonneg ha hm hp _
  · intro x hx
    rw [show profile u x = _ from profile_eq u ⟨x,hx⟩]
    exact u.c_sum hm hp _
  · intro x hx
    let x₀ : X := ⟨x,hx⟩
    rw [show profile u x = _ from profile_eq u x₀]
    exact (mul_le_mul_iff_right₀ hp).mp
      ((u.high_moment ha hm hp x₀).trans (row_bound hc hf hi x₀))
  · intro x hx y hy
    let x₀ : X := ⟨x,hx⟩
    let y₀ : X := ⟨y,hy⟩
    refine (kernel_eq hi Q x₀ y₀).trans ?_
    rw [Rectangle.kernel, show profile u x = _ from profile_eq u x₀,
      show profile u y = _ from profile_eq u y₀]
    simp only [Page.Minimum.Z, Rectangle.E, mul_assoc, u]

theorem localData (hn : p.Numerics (K : ℝ)) (hc : Comparison p lam)
    (hf : Feasible p.data Q X) (hu : Unfinished p.data Q) :
    Kernel.Local p.data K lam Q X := by
  intro i
  by_cases hi : p.t i ≤ p.b i
  · exact Or.inr (activeData hn hc hf hu hi)
  · exact Or.inl (fun x _ y _ => kernel_zero hi Q X x y)

end MR.Stability
end
end

/-! # Threshold -/
section
/-! ## A single threshold for the large-colour parameter inequalities

The choice of n uses an explicit quadratic lower bound for the exponential.
The larger iterated exponential in the selection theorem dominates the
polynomial requirement for the page argument. -/

namespace MR

theorem large_parameters (lam : ℝ) (hl : 1 ≤ lam) :
    ∃ n : ℕ, 2 ≤ n ∧ 2 ≤ Real.log (n:ℝ) ∧ ∀ r : ℕ, n ≤ r →
    (100:ℝ) ≤ r ∧ 200 ≤ Real.log (r:ℝ) ∧ 1 ≤ 1 / (100 * lam) * (r:ℝ) ∧
    2400*Real.log (r:ℝ) ≤ (1/(100*lam))^2 * (r:ℝ) ∧ 8*(lam*r) ≤ (r:ℝ)^2 ∧
    (r:ℝ)^1000 ≤ Selection.threshold r lam := by
  let c := 4800 * (100 * lam)^2
  have hpos : 0 < lam := by linarith
  have hc : 200 ≤ c := by unfold c; nlinarith [one_le_pow₀ hl (n := 2)]
  have hc' : 100 * lam ≤ c := by unfold c; nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp c)
  have hnc : c ≤ (n : ℝ) := by linarith [Real.add_one_le_exp c]
  have hnlog : c ≤ Real.log (n : ℝ) :=
    (Real.log_exp c).ge.trans (Real.log_le_log (Real.exp_pos _) hn.le)
  refine ⟨n, ?_, by linarith, ?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ (n:ℝ) by linarith)
  intro r hr
  have hnr : (n:ℝ) ≤ r := by exact_mod_cast hr
  have hnpos : (0:ℝ) < n := lt_trans (Real.exp_pos c) hn
  have hrpos := hnpos.trans_le hnr
  have hlog := hnlog.trans (Real.log_le_log hnpos hnr)
  have hs : 0 ≤ Real.log (r:ℝ) := by linarith
  have hlr : 100 * lam ≤ (r:ℝ) := hc'.trans (hnc.trans hnr)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul]
    exact (one_le_div (by positivity)).mpr hlr
  · have hseries := Real.sum_le_exp_of_nonneg hs 3
    rw [Real.exp_log hrpos] at hseries
    norm_num [Finset.sum_range_succ, Nat.factorial] at hseries
    have hsq : Real.log (r:ℝ)^2 / 2 ≤ r := by linarith
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hlog hs
    unfold c at hmul
    linarith
  · nlinarith [mul_le_mul_of_nonneg_right hlr hrpos.le, mul_pos hpos hrpos]
  · have hr1 : (1:ℝ) ≤ r := by linarith
    have h1 : 1 ≤ lam^2 * (r:ℝ)^3 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) (one_le_pow₀ hr1)
    have hx : (1000:ℝ) ≤ 10^8 * lam^2 * (r:ℝ)^3 := by linarith
    have hexp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    unfold Selection.threshold
    rw [← Real.exp_log hrpos] -- replace the base by its exponential
    rw [← Real.exp_natCast_mul, Real.exp_log hrpos]
    apply Real.exp_le_exp.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_right hx hs).trans ((hexp _).trans (hexp _))

end MR
end

/-! # Main -/
section
/-! ## The book proposition and the uniform Ramsey estimate -/
noncomputable section
namespace MR
open Real Finset Maximum

/-- Proposition 2.1 under the fixed-parameter version of Proposition 3.1.
The construction of the profile, scale, minimizing laws, kernels and
restrictions all takes place inside this proof and its dependencies. -/
theorem book_of_selection {r K : ℕ} {lam : ℝ} (hl : 1 ≤ lam) (hr : (100:ℝ) ≤ r)
    (hs : 200 ≤ log (r:ℝ)) (he : 1 ≤ 1 / (100 * lam) * (r:ℝ))
    (he2 : 2400 * log r ≤ (1 / (100 * lam))^2 * (r:ℝ))
    (ht : 8 * (lam * r) ≤ (r:ℝ)^2) (hk : (r:ℝ)^1000 ≤ K)
    (hsel : Selection.Statement r K lam) : BookStep r K (1 / (100 * lam)) := by
  intro χ hχ W b hw _ hb ha hB hN
  by_contra hno
  have hs' : 20 ≤ log (r:ℝ) := by linarith
  have hr' : (1:ℝ) ≤ r := by linarith
  have hk' : (r:ℝ)^3 ≤ K := (pow_le_pow_right₀ hr' (by decide : 3 ≤ 1000)).trans hk
  obtain ⟨D⟩ := Profile.exists_of_counterexample hw ha hno hs' he hk' hb hB hN
  let p := D.params lam hl
  have hT : 0 < lam * (r:ℝ) := mul_pos (by linarith) D.rpos
  have hl' : 0 < lam := by linarith
  have hbud := D.budget hs hk' hB hN hT (by linarith) (by field_simp)
  have hm : ∀ i, D.t i ≤ b i → log (D.M i) ≤ 4 * log r :=
    fun _ hi => D.logM_large hi hs' he
  have hk230 : (r:ℝ)^230 ≤ K := (pow_le_pow_right₀ hr' (by decide : 230 ≤ 1000)).trans hk
  have hn : p.Numerics (K : ℝ) := p.numerics (by linarith) hk230 ht
    (fun i hi => by exact_mod_cast (show D.t i ≤ K from hi.trans (hb i)))
    (fun i hi => D.a_large hi (hb i) hs' he2 hB) hm
    (fun i hi A hA hmo hj => D.page_upper i A hi hA hmo hj.le)
  have cmp : Stability.Comparison p lam :=
    ⟨D.M, hχ, fun _ hi => D.M_one hi, fun i hi => D.M_four hi (hm i hi), D.pay hl rfl,
      fun i hi A hA hmo hj => D.page_upper i A hi hA hmo hj⟩
  have num : Kernel.Parameters p.data K lam := ⟨hr,hk,hl,rfl,ht⟩
  exact D.impossible hχ hr hl hm hbud hn
    (fun hbd => Kernel.kernelInput num hbd (fun _ _ hf hu => Stability.localData hn cmp hf hu)) hsel

/-- Conditional reduction of the stated theorem, with both ranges
of colours and the dependence of k on r explicit. -/
theorem main_of_selection (hs : Selection.AsymptoticStatement)
    (hf : ∀ n, SmallColours n) : MainStatement := by
  obtain ⟨lam,hl,h⟩ := hs
  obtain ⟨s,_,hsel⟩ := h lam le_rfl
  obtain ⟨n,hn,hlog,hcon⟩ := large_parameters lam hl
  let r₀ := max n s
  have hr : n ≤ r₀ := le_max_left _ _
  have hp : 0 < lam := by linarith
  have hlog' : 2 ≤ log r₀ := hlog.trans (log_le_log (by positivity) (by exact_mod_cast hr))
  have he : 1 / (100 * lam) ≤ (1:ℝ) / 100 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine main_of_book hlog' (hn.trans hr) (by positivity) he ?_ (hf r₀)
  intro r hr'
  obtain ⟨k,hk⟩ := exists_nat_gt (Selection.threshold r lam)
  refine ⟨k,fun K hK => ?_⟩
  have ht := hk.le.trans (show (k:ℝ) ≤ K by exact_mod_cast hK)
  obtain ⟨hr100,hs200,he1,he2,hT,hK⟩ := hcon r (hr.trans hr')
  exact book_of_selection hl hr100 hs200 he1 he2 hT (hK.trans ht)
    (hsel r ((le_max_right n s).trans hr') K ht)

end MR
end
end

/-! # Consequences -/
section
/-! ## Power form of the bound and a growth-rate consequence -/
noncomputable section
namespace MR
open Real Filter

variable {r k : ℕ} {c : ℝ}

theorem exponent_eq (hr : 2 ≤ r) (c : ℝ) (k : ℕ) :
    (r:ℝ)^(r*k) * exp (-c * k * log r) = (r:ℝ)^(((r:ℝ)-c)*k) := by
  have hr' : (0:ℝ) < r := by positivity
  rw [← Real.rpow_natCast, rpow_def_of_pos hr', rpow_def_of_pos hr',
    ← exp_add, Nat.cast_mul]
  congr 1
  ring

theorem exponent_rate (hr : 2 ≤ r) (h : Rate ramsey r c) :
    ∀ᶠ k : ℕ in atTop, (ramsey r k : ℝ) ≤ (r:ℝ)^(((r:ℝ)-c)*k) := by
  obtain ⟨k₀,hk⟩ := h
  filter_upwards [eventually_ge_atTop k₀] with k hkk
  rw [← exponent_eq hr]
  exact hk k hkk

theorem root_rate (hr : 2 ≤ r) (h : Rate ramsey r c) :
    limsup (fun k : ℕ => (ramsey r k : ℝ) ^ (1 / (k:ℝ))) atTop ≤
      (r:ℝ)^((r:ℝ)-c) := by
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := (0:ℝ))
    (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  filter_upwards [exponent_rate hr h, eventually_gt_atTop 0] with k h₁ hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine (rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ 1 / (k:ℝ))).trans ?_
  rw [← Real.rpow_mul (by positivity), mul_assoc, mul_one_div_cancel hk'.ne', mul_one]

theorem asymptotic_consequences (h : MainStatement) :
    MorrisStatement ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      (∀ᶠ k : ℕ in atTop, (ramsey r k : ℝ) ≤ (r:ℝ)^(((r:ℝ)-c)*k)) ∧
      limsup (fun k : ℕ => (ramsey r k : ℝ) ^ (1 / (k:ℝ))) atTop ≤
        (r:ℝ)^((r:ℝ)-c) := by
  refine ⟨morris_of_main h, ?_⟩
  obtain ⟨c,hc,h'⟩ := h
  exact ⟨c,hc,fun r hr => ⟨exponent_rate hr (h' r hr),root_rate hr (h' r hr)⟩⟩

end MR
end
end

/-! # Cumulants -/
section
/-!
# Products of conditional cumulants

This file proves the finite algebraic and analytic transfer in Section 3.
The partition regularity estimate enters explicitly through the counting
inequality on a whole family of lists. All the averages are finite sums.
-/

noncomputable section
open Finset IncidenceAlgebra
open scoped Classical

namespace MR.Cumulants

section Mobius

variable {P : Type*} [Fintype P] [SemilatticeInf P] [OrderTop P]
  [LocallyFiniteOrder P] [DecidableEq P]

/-- The Möbius weight at the one-block partition in the application. -/
def coeff (p : P) : ℝ := mu ℝ p ⊤

def cumulant (g : P → ℝ) : ℝ := ∑ p, coeff p * g p

theorem coeff_zeta (s : P) :
    (∑ p : P, if s ≤ p then coeff p else 0) = if s = ⊤ then 1 else 0 := by
  have hf : univ.filter (fun p : P => s ≤ p) = Icc s ⊤ := by ext; simp
  rw [← sum_filter, hf]
  exact sum_Icc_mu_left s ⊤

omit [OrderTop P] in
/-- Expansion in the basis of indicators of principal upper sets. -/
theorem zeta_expand (g : P → ℝ) :
    ∃ f : P → ℝ, ∀ t, g t = ∑ s, if s ≤ t then f s else 0 := by
  refine ⟨fun s => ∑ u, if u ≤ s then mu ℝ u s * g u else 0, ?_⟩
  intro t
  simp only [Finset.ite_sum_zero]
  rw [sum_comm]
  conv_lhs => rw [← Fintype.sum_ite_eq' t g]
  apply sum_congr rfl
  intro u _
  have hf : univ.filter (fun s : P => u ≤ s ∧ s ≤ t) = Icc u t := by ext; simp
  have h := congrArg (fun x : ℝ => x * g u) (sum_Icc_mu_right (𝕜 := ℝ) u t)
  rw [← hf, sum_mul, sum_filter] at h
  simpa only [ite_mul, one_mul, zero_mul, ← ite_and, and_comm] using h.symm

theorem contracted (g : P → ℝ) (p : P) :
    (∑ q, coeff q * g (p ⊓ q)) = if p = ⊤ then cumulant g else 0 := by
  by_cases hp : p = ⊤
  · simp [hp, cumulant]
  rw [ite_eq_right hp]
  obtain ⟨f, hf⟩ := zeta_expand g
  simp only [hf, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  by_cases hs : s ≤ p
  · have hne : s ≠ ⊤ := by
      rintro rfl
      exact hp (top_le_iff.mp hs)
    have h := congrArg (fun x : ℝ => x * f s) (coeff_zeta s)
    simpa only [le_inf_iff, hs, true_and, sum_mul, ite_mul, mul_ite,
      zero_mul, mul_zero, ite_eq_right hne] using h
  · simp [le_inf_iff, hs]

/-- Möbius weights are idempotent under meet convolution. -/
theorem meet_identity (g : P → ℝ) :
    (∑ p, ∑ q, coeff p * coeff q * g (p ⊓ q)) = cumulant g := by
  simp only [mul_assoc, ← mul_sum, contracted, mul_ite, mul_zero]
  simp [coeff]

end Mobius

section Gram

variable {A P K : Type*} [Fintype A] [Fintype P] [Fintype K]

/-- Both indices use the same vector of weights. The weights are allowed
to be signed except when taking a weighted average of absolute errors. -/
def pair (w : A → ℝ) (f : A → A → ℝ) : ℝ :=
  ∑ a, ∑ b, w a * w b * f a b

def dot (u v : K → ℝ) : ℝ := ∑ k, u k * v k

def mix (c : P → ℝ) (v : P → K → ℝ) (k : K) : ℝ := ∑ p, c p * v p k

theorem pair_dot (c : P → ℝ) (u v : P → K → ℝ) :
    pair c (fun p q => dot (u p) (v q)) = dot (mix c u) (mix c v) := by
  unfold pair dot mix
  simp only [sum_mul_sum]
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm (f := fun p k => ∑ q, c p * c q * (u p k * v q k))]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

theorem gram_average (w : A → ℝ) (v : A → K → ℝ) :
    pair w (fun a b => dot (v a) (v b)) = ∑ k, (mix w v k)^2 := by
  rw [pair_dot]
  simp [dot, sq]

theorem pair_swap (w : A → ℝ) (c : P → ℝ) (h : A → A → P → P → ℝ) :
    pair w (fun a b => pair c (h a b)) =
    pair c (fun p q => pair w (fun a b => h a b p q)) := by
  let f := fun (x : A × A) (y : P × P) =>
    w x.1 * w x.2 * (c y.1 * c y.2 * h x.1 x.2 y.1 y.2)
  have hs : (∑ x, ∑ y, f x y) = ∑ y, ∑ x, f x y := sum_comm
  simp only [f, Fintype.sum_prod_type] at hs
  simp only [pair, mul_sum]
  rw [hs]
  simp only [mul_left_comm]

theorem pair_sub (w : A → ℝ) (f g : A → A → ℝ) :
    pair w f - pair w g = pair w (fun a b => f a b - g a b) := by
  simp only [pair, mul_sub, sum_sub_distrib]

theorem abs_pair (w : A → ℝ) (f : A → A → ℝ) :
    |pair w f| ≤ pair (fun a => |w a|) (fun a b => |f a b|) := by
  unfold pair
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul, le_refl])

theorem pair_const_bound (c : P → ℝ) (f : P → P → ℝ) {ε : ℝ}
    (hf : ∀ p q, |f p q| ≤ ε) :
    |pair c f| ≤ (∑ p, |c p|)^2 * ε := by
  apply (abs_pair c f).trans
  unfold pair
  rw [sq, sum_mul_sum, sum_mul]
  apply sum_le_sum
  intro p _
  rw [sum_mul]
  apply sum_le_sum
  intro q _
  exact mul_le_mul_of_nonneg_left (hf p q) (by positivity)

/-- An averaged counting bound for each pair of decorations gives a
comparison with a single square, losing the squared coefficient ℓ¹ norm. -/
theorem transfer (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (c : P → ℝ)
    (m : A → A → P → P → ℝ) (v : A → P → K → ℝ) {ε : ℝ}
    (hcount : ∀ p q, pair w (fun a b =>
      |m a b p q - dot (v a p) (v b q)|) ≤ ε) :
    |pair w (fun a b => pair c (m a b)) -
      ∑ k, (mix w (fun a => mix c (v a)) k)^2| ≤ (∑ p, |c p|)^2 * ε := by
  rw [← gram_average, pair_sub]
  simp only [← pair_dot, pair_sub]
  rw [pair_swap]
  apply pair_const_bound
  intro p q
  apply (abs_pair _ _).trans
  simpa only [abs_of_nonneg (hw _)] using hcount p q

end Gram

section Products

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {P : J → Type*} [∀ j, Fintype (P j)]
  [∀ j, SemilatticeInf (P j)] [∀ j, OrderTop (P j)]
  [∀ j, LocallyFiniteOrder (P j)] [∀ j, DecidableEq (P j)]

/-- A different partition lattice may be used for each list. -/
def weight (p : ∀ j, P j) : ℝ := ∏ j, coeff (p j)

theorem product_meet (g : ∀ j, P j → ℝ) :
    (∏ j, cumulant (g j)) =
      pair weight (fun p q => ∏ j, g j (p j ⊓ q j)) := by
  simp only [← meet_identity]
  rw [Fintype.prod_sum]
  unfold pair weight
  apply sum_congr rfl
  intro p _
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem weight_mass :
    (∑ p : ∀ j, P j, |weight p|) = ∏ j, ∑ p : P j, |coeff p| := by
  simp only [weight, abs_prod, Fintype.prod_sum]

variable {K : J → Type*} [∀ j, Fintype (K j)]

/-- Tensor products in coordinates. -/
def tensor (v : ∀ j, K j → ℝ) (k : ∀ j, K j) : ℝ := ∏ j, v j (k j)

theorem tensor_dot (v u : ∀ j, K j → ℝ) :
    dot (tensor v) (tensor u) = ∏ j, dot (v j) (u j) := by
  simp only [dot, tensor, Fintype.prod_sum, prod_mul_distrib]

variable {A : Type*} [Fintype A]

/-- For each list, sum its block features with Möbius coefficients. -/
def cumulantFeature (v : ∀ j, A → P j → K j → ℝ) (a : A) (k : ∀ j, K j) : ℝ :=
  ∏ j, mix coeff (v j a) (k j)

omit [∀ j, Fintype (K j)] [Fintype A] in
theorem mix_tensor (v : ∀ j, A → P j → K j → ℝ) (a : A) :
    mix weight (fun p : ∀ j, P j => tensor (fun j => v j a (p j))) =
      cumulantFeature v a := by
  funext k
  simp only [mix, tensor, weight, cumulantFeature, Fintype.prod_sum, prod_mul_distrib]

/-- The left side of the counting hypothesis is a single average for a
disjoint union, conditional on the same cells across the lists. The
conclusion is the comparison with the squared norm in the manuscript. -/
theorem product_transfer (w : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (g : ∀ j, A → A → P j → ℝ) (v : ∀ j, A → P j → K j → ℝ) {ε : ℝ}
    (hcount : ∀ p q : ∀ j, P j, pair w (fun a b =>
      |(∏ j, g j a b (p j ⊓ q j)) -
       (∏ j, dot (v j a (p j)) (v j b (q j)))|) ≤ ε) :
    |pair w (fun a b => ∏ j, cumulant (g j a b)) -
      ∑ k, (mix w (cumulantFeature v) k)^2| ≤ (∏ j, ∑ p : P j, |coeff p|)^2 * ε := by
  let V := fun (a : A) (p : ∀ j, P j) => tensor (fun j => v j a (p j))
  let M := fun (a b : A) (p q : ∀ j, P j) => ∏ j, g j a b (p j ⊓ q j)
  have h : ∀ p q, pair w (fun a b => |M a b p q - dot (V a p) (V b q)|) ≤ ε := by
    simpa only [M, V, tensor_dot] using hcount
  simpa only [M, V, mix_tensor, product_meet, weight_mass] using
    transfer w hw weight M V h

end Products

section Partitions

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]

/-- Partitions of the positions are equivalence relations. The order
is refinement and the meet groups the positions with both endpoints equal. -/
scoped instance partitionFintype (I : Type*) [Fintype I] : Fintype (Setoid I) :=
  Fintype.ofInjective (fun s : Setoid I => fun x y => s x y) (by
    intro s t h
    exact Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))

scoped instance partitionOrder (I : Type*) [Fintype I] : LocallyFiniteOrder (Setoid I) :=
  Fintype.toLocallyFiniteOrder

omit [Fintype I] in
theorem meet_blocks (p q : Setoid I) (i j : I) :
    Quotient.mk (p ⊓ q) i = Quotient.mk (p ⊓ q) j ↔
    Quotient.mk p i = Quotient.mk p j ∧ Quotient.mk q i = Quotient.mk q j := by
  simp only [Quotient.eq]
  rfl

theorem partition_count (I : Type*) [Fintype I] :
    Fintype.card (Setoid I) ≤ Fintype.card I ^ Fintype.card I := by
  let f := fun (p : Setoid I) (i : I) => (Quotient.mk p i).out
  have he : ∀ (p : Setoid I) (i j : I), p i j ↔ f p i = f p j := by
    intro p i j
    rw [← Quotient.eq]
    exact ⟨fun h => congrArg Quotient.out h, fun h => by
      have hh := congrArg (Quotient.mk p) h
      simpa only [f, Quotient.out_eq] using hh⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Setoid.ext fun i j => by rw [he p, he q, h]
  simpa only [Fintype.card_fun] using Fintype.card_le_of_injective f hf

/-- Product of block moments for the conditional laws with point weights
u and v. Each block uses a single pair of points in its moment. -/
def blockMoment (Z : I → X → X → ℝ) (u v : X → ℝ) (p : Setoid I) : ℝ :=
  ∏ C : Quotient p, ∑ x, ∑ y, u x * v y *
    ∏ i : I with Quotient.mk p i = C, Z i x y

def joint (Z : I → X → X → ℝ) (u v : X → ℝ) : ℝ :=
  cumulant (blockMoment Z u v)

/-- Law of independent points indexed by the blocks of p. -/
def draw (p : Setoid I) (u : X → ℝ) (x : Quotient p → X) : ℝ :=
  ∏ C, u (x C)

/-- The graph term with one independent point per left and right block. -/
def graphTerm (Z : I → X → X → ℝ) (u v : X → ℝ) (p q : Setoid I) : ℝ :=
  ∑ x : Quotient p → X, ∑ y : Quotient q → X, draw p u x * draw q v y *
    ∏ i, Z i (x (Quotient.mk p i)) (y (Quotient.mk q i))

/-- Mean tensor of the per-position vectors with sampling shared within a block. -/
def momentFeature (V : I → X → K → ℝ) (u : X → ℝ) (p : Setoid I) (k : I → K) : ℝ :=
  ∑ x : Quotient p → X, draw p u x * ∏ i, V i (x (Quotient.mk p i)) (k i)

def gram (V : I → X → K → ℝ) (i : I) (x y : X) : ℝ :=
  dot (V i x) (V i y)

theorem graphTerm_dot (V : I → X → K → ℝ) (u v : X → ℝ) (p q : Setoid I) :
    graphTerm (gram V) u v p q =
      dot (momentFeature V u p) (momentFeature V v q) := by
  unfold graphTerm gram
  simp only [← tensor_dot]
  unfold dot momentFeature tensor
  simp only [sum_mul_sum]
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

end Partitions

section Coefficients

variable {I : Type*} [Fintype I]

/-- Split the classes of p into a distinguished class and its complement. -/
def cut (p : Setoid I) (a : Quotient p) : Setoid I :=
  Setoid.ker fun i => Quotient.mk p i = a

/-- Identify the distinguished class a with class b. -/
def merge (p : Setoid I) (a b : Quotient p) : Setoid I :=
  Setoid.ker fun i => if Quotient.mk p i = a then b else Quotient.mk p i

omit [Fintype I] in
theorem merge_self (p : Setoid I) (a : Quotient p) : merge p a a = p := by
  apply Setoid.ext
  intro x y
  unfold merge
  rw [Setoid.ker_def, ← Quotient.eq]
  split_ifs <;> grind

omit [Fintype I] in
theorem merge_injective (p : Setoid I) (a : Quotient p) :
    Function.Injective (merge p a) := by
  have h : ∀ b c : Quotient p, b ≠ a → merge p a c a.out b.out → c = b := by
    intro b c hb hbc
    unfold merge at hbc
    rw [Setoid.ker_def] at hbc
    simpa only [Quotient.out_eq, ite_true, ite_eq_right hb] using hbc
  have hr : ∀ b : Quotient p, merge p a b a.out b.out := by
    intro b
    unfold merge
    rw [Setoid.ker_def]
    simp only [Quotient.out_eq, ite_true, ite_self]
  intro b c he
  by_cases hb : b = a
  · by_cases hc : c = a
    · exact hb.trans hc.symm
    exact h c b hc (he.symm ▸ hr c)
  exact (h b c hb (he ▸ hr b)).symm

omit [Fintype I] in
theorem cut_merge (p : Setoid I) (a b : Quotient p) :
    cut p a ⊓ merge p a b = p := by
  apply Setoid.ext
  intro x y
  change ((Quotient.mk p x = a) = (Quotient.mk p y = a) ∧
    (if Quotient.mk p x = a then b else Quotient.mk p x) =
    (if Quotient.mk p y = a then b else Quotient.mk p y)) ↔ _
  rw [← Quotient.eq]
  split_ifs <;> grind

theorem merge_card (p : Setoid I) (a b : Quotient p) (hb : b ≠ a) :
    Fintype.card (Quotient (merge p a b)) = Fintype.card (Quotient p) - 1 := by
  let f := fun i => if Quotient.mk p i = a then b else Quotient.mk p i
  have hr : Set.range f = {x | ¬x = a} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Set.mem_ofPred_eq, f]
      split_ifs <;> assumption
    · intro hx
      exact ⟨x.out, by simp only [f, Quotient.out_eq, ite_eq_right (show x ≠ a from hx)]⟩
  have h := Fintype.card_congr (Setoid.quotientKerEquivRange f)
  have h' : Fintype.card (Set.range f) = Fintype.card (Quotient p) - 1 := by
    refine (Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Set.ext_iff.mp hr x))).trans ?_
    exact (Fintype.card_subtype_compl (fun x => x = a)).trans
      (by rw [Fintype.card_subtype_eq])
  exact h.trans h'

omit [Fintype I] in
theorem merge_of_cut (p q : Setoid I) (a : Quotient p)
    (h : cut p a ⊓ q = p) : ∃ b, merge p a b = q := by
  have hpq : p ≤ q := h ▸ (inf_le_right : cut p a ⊓ q ≤ q)
  have hout : ∀ x y, Quotient.mk p x ≠ a → Quotient.mk p y ≠ a →
      (q x y ↔ Quotient.mk p x = Quotient.mk p y) := by
    intro x y hx hy
    rw [Quotient.eq]
    refine ⟨fun hxy => ?_, fun hxy => Setoid.le_def.mp hpq hxy⟩
    have hh : (cut p a ⊓ q) x y := ⟨by
      unfold cut
      rw [Setoid.ker_def]
      simp [hx, hy], hxy⟩
    rwa [h] at hh
  by_cases he : ∃ y, Quotient.mk p y ≠ a ∧ q a.out y
  · obtain ⟨y, hy, hay⟩ := he
    let b := Quotient.mk p y
    let F := fun i => if Quotient.mk p i = a then b else Quotient.mk p i
    have hF : ∀ i, F i ≠ a := by intro i; unfold F; split_ifs <;> assumption
    have hr : ∀ i, q i (F i).out := by
      intro i
      have hs : ∀ x z, Quotient.mk p x = Quotient.mk p z → q x z :=
        fun _ _ hz => Setoid.le_def.mp hpq (Quotient.eq.mp hz)
      unfold F
      split_ifs with hi
      · exact q.trans (hs i a.out (by rw [Quotient.out_eq, hi]))
          (q.trans hay (hs y b.out (by rw [Quotient.out_eq])))
      exact hs i _ (Quotient.out_eq _).symm
    refine ⟨b, Setoid.ext fun i j => ?_⟩
    have hi : Quotient.mk p (F i).out ≠ a := by rw [Quotient.out_eq]; exact hF i
    have hj : Quotient.mk p (F j).out ≠ a := by rw [Quotient.out_eq]; exact hF j
    have ho := hout _ _ hi hj
    rw [Quotient.out_eq, Quotient.out_eq] at ho
    change F i = F j ↔ _
    rw [← ho]
    exact ⟨fun hxy => q.trans (hr i) (q.trans hxy (q.symm (hr j))),
      fun hxy => q.trans (q.symm (hr i)) (q.trans hxy (hr j))⟩
  · refine ⟨a, (merge_self p a).trans (le_antisymm hpq ?_)⟩
    have ha : ∀ i j, Quotient.mk p i = a → q i j → Quotient.mk p j = a := by
      intro i j hi hij
      by_contra hj
      apply he
      have hi' : q a.out i :=
        Setoid.le_def.mp hpq (Quotient.eq.mp (by rw [Quotient.out_eq, hi]))
      exact ⟨j, hj, q.trans hi' hij⟩
    rw [Setoid.le_def]
    intro i j hij
    have hh : (cut p a ⊓ q) i j :=
      ⟨propext ⟨fun hi => ha i j hi hij, fun hj => ha j i hj (q.symm hij)⟩, hij⟩
    rwa [h] at hh

/-- The only partitions surviving the meet with the cut are the
identity choice and the single merges involving the distinguished class. -/
theorem sum_merge (p : Setoid I) (a : Quotient p) (hc : cut p a ≠ ⊤) :
    ∑ b, coeff (merge p a b) = 0 := by
  have he : univ.filter (fun q => cut p a ⊓ q = p) = univ.image (merge p a) := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨merge_of_cut p q a, by rintro ⟨b, rfl⟩; exact cut_merge p a b⟩
  have h := contracted (fun q => if q = p then 1 else 0) (cut p a)
  rw [ite_eq_right hc] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [← sum_filter, he, sum_image (merge_injective p a).injOn] at h
  exact h

/-- The explicit coefficient used in the paper. Derive it by induction on
the number of blocks rather than assuming the factorial formula. -/
theorem coeff_factorial (p : Setoid I) :
    coeff p = (-1 : ℝ)^(Fintype.card (Quotient p) - 1) *
      (Nat.factorial (Fintype.card (Quotient p) - 1) : ℝ) := by
  induction hn : Fintype.card (Quotient p) using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hp : p = ⊤
    · have hle : Fintype.card (Quotient p) ≤ 1 := by
        apply Fintype.card_le_one_iff.mpr
        intro a b
        rw [← Quotient.out_eq a, ← Quotient.out_eq b, Quotient.eq]
        exact Setoid.eq_top_iff.mp hp _ _
      have hn0 : n - 1 = 0 := by omega
      simp [hn0, hp, coeff]
    obtain ⟨i,j,hij⟩ : ∃ i j, ¬ p i j := by
      by_contra! h
      exact hp (Setoid.eq_top_iff.mpr h)
    let a := Quotient.mk p i
    have hab : Quotient.mk p j ≠ a := fun h => hij (Quotient.eq.mp h.symm)
    have hc : cut p a ≠ ⊤ := by
      intro ht
      have h := Setoid.eq_top_iff.mp ht i j
      exact hab ((Iff.of_eq (Setoid.ker_def.mp h)).mp rfl)
    have hn2 : 1 < n := by
      rw [← hn]
      exact Fintype.one_lt_card_iff.mpr ⟨_, _, hab⟩
    have h := sum_merge p a hc
    rw [← add_sum_erase _ _ (mem_univ a), merge_self] at h
    have hb : ∀ b ∈ univ.erase a, coeff (merge p a b) =
        (-1 : ℝ)^(n - 2) * (Nat.factorial (n - 2) : ℝ) := by
      intro b hba
      have hcard := merge_card p a b (mem_erase.mp hba).1
      rw [hn] at hcard
      exact ih (n-1) (by omega) _ hcard
    rw [sum_congr rfl hb, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ a),
      card_univ, hn] at h
    have hn' : n-1 = n-2+1 := by omega
    rw [hn', pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [hn'] at h
    linarith only [h]

theorem coeff_bound (p : Setoid I) :
    |coeff p| ≤ (Fintype.card I : ℝ)^Fintype.card I := by
  have hc : Fintype.card (Quotient p) - 1 ≤ Fintype.card I :=
    (Nat.sub_le _ _).trans (Fintype.card_quotient_le p)
  rw [coeff_factorial, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.factorial_le hc).trans (Nat.factorial_le_pow _)

theorem coeff_sum_bound (I : Type*) [Fintype I] {D : ℕ} (h : Fintype.card I ≤ D) :
    (∑ p : Setoid I, |coeff p|) ≤ (D : ℝ)^(2 * Fintype.card I) := by
  let d := Fintype.card I
  have hpow : (d : ℝ)^d ≤ (D : ℝ)^d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) d
  have hc : (Fintype.card (Setoid I) : ℝ) ≤ (d : ℝ)^d := by
    exact_mod_cast partition_count I
  have hs := sum_le_card_nsmul univ (fun p : Setoid I => |coeff p|) ((d : ℝ)^d)
    (fun p _ => coeff_bound p)
  rw [card_univ, nsmul_eq_mul] at hs
  rw [two_mul, pow_add]
  exact hs.trans (mul_le_mul (hc.trans hpow) hpow (by positivity) (by positivity))

theorem coefficient_budget {J : Type*} [Fintype J] (B : J → Type*)
    [∀ j, Fintype (B j)] {D : ℕ} (hD : 1 ≤ D) (h : (∑ j, Fintype.card (B j)) ≤ D) :
    (∏ j, ∑ p : Setoid (B j), |coeff p|)^2 ≤ (D : ℝ)^(4 * D) := by
  have hu : ∀ j, Fintype.card (B j) ≤ D :=
    fun j => (single_le_sum (f := fun i => Fintype.card (B i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h
  have hprod (s : Finset J) :
      (∏ j ∈ s, ∑ p : Setoid (B j), |coeff p|) ≤
        ∏ j ∈ s, (D : ℝ)^(2 * Fintype.card (B j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi]
      exact mul_le_mul (coeff_sum_bound _ (hu i)) ih
        (prod_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) (by positivity)
  have hh := hprod univ
  rw [prod_pow_eq_pow_sum, ← mul_sum] at hh
  refine (pow_le_pow_left₀ (prod_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => abs_nonneg _))) hh 2).trans ?_
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by exact_mod_cast hD)
  omega

end Coefficients

section Joint

variable {J A X K : Type*} [Fintype J] [Fintype A] [Fintype X] [Fintype K]
  {I : J → Type*} [∀ j, Fintype (I j)]

/-- A single counting estimate is required for each pair of tuples of
partitions. It compares the disjoint union of block graphs with independent
edges, before the Möbius coefficients are applied. -/
def Counts (w : A → ℝ) (u : A → X → ℝ) (Z : ∀ j, I j → X → X → ℝ) (ε : ℝ) : Prop :=
  ∀ p q : ∀ j, Setoid (I j), pair w (fun a b =>
    |(∏ j, blockMoment (Z j) (u a) (u b) (p j ⊓ q j)) -
     (∏ j, graphTerm (Z j) (u a) (u b) (p j) (q j))|) ≤ ε

/-- Approximate positivity of products of arbitrary conditional joint
cumulants. The weights w select the two cells independently, u gives the
conditional point masses, and V allows repeated or distinct coordinates. -/
theorem joint_lower (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (u : A → X → ℝ)
    (V : ∀ j, I j → X → K → ℝ) {ε : ℝ}
    (hc : Counts w u (fun j => gram (V j)) ε) :
    -((∏ j, ∑ p : Setoid (I j), |coeff p|)^2 * ε) ≤
      pair w (fun a b => ∏ j, joint (gram (V j)) (u a) (u b)) := by
  let g := fun j a b => blockMoment (gram (V j)) (u a) (u b)
  let v := fun j a => momentFeature (V j) (u a)
  have ht := product_transfer w hw g v (ε := ε) (by
    intro p q
    simpa only [g, v, graphTerm_dot] using hc p q)
  have hn : 0 ≤ ∑ k, (mix w (cumulantFeature v) k)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  exact (abs_le.mp ht).1.trans (sub_le_self _ hn)

/-- Quantitative version of the preceding transfer with the constants
of the manuscript. For fixed λ and all large r the hypothesis D ≤ r⁴ holds. -/
theorem joint_product_bound (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (u : A → X → ℝ)
    (V : ∀ j, I j → X → K → ℝ) {r D : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hDr : D ≤ r^4) (hsize : (∑ j, Fintype.card (I j)) ≤ D)
    (hc : Counts w u (fun j => gram (V j)) (1 / (r : ℝ)^(500 * D))) :
    -(1 / (r : ℝ)^(100 * D)) ≤
      pair w (fun a b => ∏ j, joint (gram (V j)) (u a) (u b)) := by
  refine le_trans (neg_le_neg ?_) (joint_lower w hw u V hc)
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr'
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  have hb := coefficient_budget I hD hsize
  have hb' := hb.trans (pow_le_pow_left₀ (by positivity)
    (show (D : ℝ) ≤ (r : ℝ)^4 by exact_mod_cast hDr) _)
  refine (mul_le_mul_of_nonneg_right hb' (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ hr' (by omega)

end Joint

section Signed

variable {A I S : Type*} [Fintype A] [Fintype I] [Fintype S]

theorem pair_sum (w : A → ℝ) (c : I → ℝ) (f : I → A → A → ℝ) :
    pair w (fun a b => ∑ i, c i * f i a b) = ∑ i, c i * pair w (f i) := by
  simp only [pair, mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem signed_expansion (w : A → ℝ) (n : ℕ) (c : I → ℝ) (f : I → A → A → ℝ) :
    pair w (fun a b => (∑ i, c i * f i a b)^n) =
      ∑ p : Fin n → I, (∏ j, c (p j)) * pair w (fun a b => ∏ j, f (p j) a b) := by
  simp only [Fintype.sum_pow, prod_mul_distrib]
  exact pair_sum w (fun p : Fin n → I => ∏ j, c (p j))
    (fun p a b => ∏ j, f (p j) a b)

omit [Fintype I] in
theorem abs_product_bound (θ : I → ℝ) (hθ : ∀ i, |θ i| ≤ 1) (s : Finset I) :
    |∏ i ∈ s, θ i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, abs_mul]
    exact (mul_le_mul (hθ a) ih (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- High powers of a signed sum are compared with the unsigned sum
using only lower bounds for the averages of ordered products. -/
theorem signed_power (w : A → ℝ) (n : ℕ) (f : I → A → A → ℝ)
    (c θ : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hθ : ∀ i, |θ i| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hprod : ∀ p : Fin n → I, -δ ≤ pair w (fun a b => ∏ j, f (p j) a b)) :
    pair w (fun a b => (∑ i, c i * θ i * f i a b)^n) ≤
      pair w (fun a b => (∑ i, c i * f i a b)^n) + (∑ i, c i)^n * (2 * δ) := by
  rw [signed_expansion w n (fun i => c i * θ i), signed_expansion, Fintype.sum_pow,
    sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [prod_mul_distrib, mul_assoc, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun j _ => hc (p j)))
  have hb := abs_le.mp (abs_product_bound (fun j => θ (p j)) (fun j => hθ (p j)) univ)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr (hprod p)),
    mul_nonneg (sub_nonneg.mpr hb.1) hδ]

/-- The all-equal block sizes have weight α; all other compositions are
indexed by S and have nonnegative weights β. The uncentred moment identity
and its upper bound enter through hmoment. The remaining hypotheses are
the product bounds supplied by the preceding comparison with squares. -/
theorem signed_comparison (w : A → ℝ) (n : ℕ) (f : I → A → A → ℝ)
    (c θ : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hθ : ∀ i, |θ i| ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (β : S → ℝ) (hβ : ∀ s, 0 ≤ β s)
    (rest : S → A → A → ℝ) {δ M : ℝ} (hδ : 0 ≤ δ)
    (hprod : ∀ p : Fin n → I, -δ ≤ pair w (fun a b => ∏ j, f (p j) a b))
    (hrest : ∀ s, -δ ≤ pair w (rest s))
    (hmoment : α * pair w (fun a b => (∑ i, c i * f i a b)^n) +
      ∑ s, β s * pair w (rest s) ≤ M) :
    α * pair w (fun a b => (∑ i, c i * θ i * f i a b)^n) ≤
      M + (2 * α * (∑ i, c i)^n + ∑ s, β s) * δ := by
  have h := mul_le_mul_of_nonneg_left (signed_power w n f c θ hc hθ hδ hprod) hα
  have hr : (∑ s, β s) * (-δ) ≤ ∑ s, β s * pair w (rest s) := by
    rw [sum_mul]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hrest s) (hβ s)
  linarith only [h, hr, hmoment]

end Signed

end MR.Cumulants
end

/-! # Shift -/
section
/-! ## Translation invariance of joint cumulants and the low orders -/
noncomputable section
namespace MR.Cumulants
open Finset
open scoped Classical

variable {I Ω : Type*} [Fintype I] [Fintype Ω]
  {u v : Ω → ℝ} {Z Y : I → Ω → Ω → ℝ}

def fiber (p : Setoid I) (a : Quotient p) : Finset I :=
  univ.filter fun i => Quotient.mk p i = a

def momentOn (Z : I → Ω → Ω → ℝ) (u v : Ω → ℝ) (s : Finset I) :=
  ∑ x, ∑ y, u x * v y * ∏ i ∈ s, Z i x y

lemma fiber_mem (p : Setoid I) (i j : I) :
    j ∈ fiber p (Quotient.mk p i) ↔ p j i := by
  simp [fiber, Quotient.eq]

omit [Fintype I] in
lemma constant_moment (hu : ∑ x, u x = 1) (hv : ∑ x, v x = 1)
    (i : I) (hi : ∀ x y, Z i x y = 1) (s : Finset I)
    (hs : ∀ j ∈ s, j = i) : momentOn Z u v s = 1 := by
  have h (x y) : (∏ j ∈ s, Z j x y) = 1 :=
    prod_eq_one fun j hj => by rw [hs j hj, hi]
  simp only [momentOn, h, mul_one, ← mul_sum, hv, hu]

lemma split_constant (hu : ∑ x, u x = 1) (hv : ∑ x, v x = 1)
    (i : I) (hi : ∀ x y, Z i x y = 1)
    (p q : Setoid I) (hp : ∀ j k, j ≠ i → k ≠ i → p j k) :
    blockMoment Z u v (p ⊓ q) = blockMoment Z u v q := by
  let g := fun (s : Setoid I) (a : Quotient s) => momentOn Z u v (fiber s a)
  have pick (s : Setoid I) (a : Quotient s) (ha : g s a ≠ 1) :
      ∃ j, j ≠ i ∧ Quotient.mk s j = a := by
    by_contra! hn
    apply ha
    exact constant_moment hu hv i hi _ fun j hj =>
      Classical.byContradiction fun hji => hn j hji (mem_filter.mp hj).2
  have eq (j : I) (hj : j ≠ i) :
      g (p ⊓ q) (Quotient.mk _ j) = g q (Quotient.mk _ j) := by
    unfold g momentOn
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (fun z => u x * v y * z) ?_
    apply prod_subset
    · intro k hk
      exact (fiber_mem _ _ _).mpr ((fiber_mem _ _ _).mp hk).2
    · intro k hk hk'
      by_cases hki : k = i
      · rw [hki, hi]
      · exact (hk' ((fiber_mem _ _ _).mpr ⟨hp k j hki hj,(fiber_mem _ _ _).mp hk⟩)).elim
  let f : Quotient (p ⊓ q) → Quotient q := fun a => Quotient.mk q a.out
  have fe (j : I) : f (Quotient.mk _ j) = Quotient.mk _ j :=
    Quotient.eq.mpr (show (p ⊓ q) _ j from Quotient.eq.mp (Quotient.out_eq _)).2
  change ∏ a, g (p ⊓ q) a = ∏ b, g q b
  refine prod_bij_ne_one (fun a _ _ => f a) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _ ha b _ hb hab
    obtain ⟨j,hj,rfl⟩ := pick _ _ ha
    obtain ⟨k,hk,rfl⟩ := pick _ _ hb
    rw [fe, fe] at hab
    exact Quotient.eq.mpr ⟨hp j k hj hk,Quotient.eq.mp hab⟩
  · intro b _ hb
    obtain ⟨j,hj,rfl⟩ := pick _ _ hb
    exact ⟨_,mem_univ _,(eq j hj).symm ▸ hb,fe j⟩
  · intro a _ ha
    obtain ⟨j,hj,rfl⟩ := pick _ _ ha
    rw [fe]
    exact eq j hj

theorem joint_one [Nontrivial I] (hu : ∑ x, u x = 1) (hv : ∑ x, v x = 1)
    (i : I) (hi : ∀ x y, Z i x y = 1) : joint Z u v = 0 := by
  let p := Setoid.ker fun j => j = i
  have hne : p ≠ ⊤ := by
    obtain ⟨j,hj⟩ := exists_ne i
    intro hp
    exact hj ((Iff.of_eq (Setoid.ker_def.mp (Setoid.eq_top_iff.mp hp i j))).mp rfl)
  have hp : ∀ j k, j ≠ i → k ≠ i → p j k := by
    intro j k hj hk
    simp [p, Setoid.ker_def, hj, hk]
  have h := contracted (blockMoment Z u v) p
  simp only [split_constant hu hv i hi p _ hp, ite_eq_right hne] at h
  exact h

lemma block_change (u v : Ω → ℝ) {i : I} {c : ℝ}
    (ho : ∀ j, j ≠ i → Y j = Z j) (hi : ∀ x y, Y i x y = Z i x y - c)
    (p : Setoid I) :
    blockMoment Y u v p = blockMoment Z u v p -
      c * blockMoment (Function.update Z i (fun _ _ => 1)) u v p := by
  let a := Quotient.mk p i
  let g := fun (W : I → Ω → Ω → ℝ) (b : Quotient p) => momentOn W u v (fiber p b)
  let U := Function.update Z i (fun _ _ => (1:ℝ))
  have he (W : I → Ω → Ω → ℝ) (hw : ∀ j, j ≠ i → W j = Z j) :
      blockMoment W u v p = g W a * ∏ b ∈ univ.erase a, g Z b := by
    change ∏ b, g W b = _
    rw [← mul_prod_erase _ _ (mem_univ a)]
    congr 1
    refine prod_congr rfl fun b hb => ?_
    unfold g momentOn
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (fun z => u x * v y * z) ?_
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by
      rintro rfl
      exact (mem_erase.mp hb).1 (mem_filter.mp hj).2.symm
    rw [hw j hji]
  have hu : ∀ j, j ≠ i → U j = Z j := fun _ h => Function.update_of_ne h _ _
  rw [he Y ho, he Z (fun _ _ => rfl), he U hu, ← mul_assoc, ← sub_mul]
  congr 1
  have hfa : i ∈ fiber p a := mem_filter.mpr ⟨mem_univ _,rfl⟩
  unfold g momentOn
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  have hj (W : I → Ω → Ω → ℝ) (hw : ∀ j, j ≠ i → W j = Z j) :
      (∏ j ∈ fiber p a, W j x y) = W i x y * ∏ j ∈ (fiber p a).erase i, Z j x y := by
    rw [← mul_prod_erase _ _ hfa]
    congr 1
    exact prod_congr rfl fun j h => by rw [hw j (mem_erase.mp h).1]
  rw [hj Y ho, hj Z (fun _ _ => rfl), hj U hu, hi, show U i x y = 1 by simp [U]]
  ring

theorem joint_change [Nontrivial I] (hu : ∑ x, u x = 1) (hv : ∑ x, v x = 1)
    {i : I} {c : ℝ} (ho : ∀ j, j ≠ i → Y j = Z j) (hi : ∀ x y, Y i x y = Z i x y - c) :
    joint Y u v = joint Z u v := by
  have h0 := joint_one (Z := Function.update Z i (fun _ _ => 1)) hu hv i (by simp)
  unfold joint cumulant at *
  simp only [block_change u v ho hi, mul_sub, sum_sub_distrib]
  simp_rw [mul_left_comm _ c, ← mul_sum, h0, mul_zero, sub_zero]

theorem joint_shift [Nontrivial I] (hu : ∑ x, u x = 1) (hv : ∑ x, v x = 1)
    (Z : I → Ω → Ω → ℝ) (c : I → ℝ) :
    joint (fun i x y => Z i x y - c i) u v = joint Z u v := by
  have hc (s : Finset I) :
      joint (fun i x y => Z i x y - if i ∈ s then c i else 0) u v = joint Z u v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      refine Eq.trans (joint_change hu hv (i := i) (c := c i) ?_ ?_) ih
      · intro j hj
        simp [hj]
      · intro x y
        simp [hi]
  simpa using hc univ

end MR.Cumulants
end
end

/-! # Norms -/
section
/-!
# From signed conditional moments to uniform bounds on cumulant tensors

The probability space consists of two independently sampled cells. The signed
tests in the moment hypotheses are fixed before these cells are sampled.
The conclusion holds on one event for every coordinate, every cubic sign
pattern and every real frequency in every cube of positive radius.
-/
noncomputable section
open Finset Real MR.Cumulants
open scoped Classical

namespace MR.Norms

variable {A : Type*} [Fintype A] {w : A → ℝ} {r d : ℕ} {L : ℝ}

section Events

def mass (w : A → ℝ) (P : A → A → Prop) : ℝ :=
  pair w (fun a b => if P a b then 1 else 0)

def loss (w : A → ℝ) (P : A → A → Prop) : ℝ :=
  mass w (fun a b => ¬ P a b)

lemma pair_mono (hw : ∀ a, 0 ≤ w a) {f g : A → A → ℝ}
    (h : ∀ a b, f a b ≤ g a b) : pair w f ≤ pair w g :=
  sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (hw a) (hw b))

lemma retain (hw : ∀ a, 0 ≤ w a) (P Q : A → A → Prop) :
    mass w P - loss w Q ≤ mass w (fun a b => P a b ∧ Q a b) := by
  unfold loss mass
  rw [pair_sub]
  apply pair_mono hw
  intro a b
  by_cases hp : P a b <;> by_cases hq : Q a b <;> simp [hp, hq]

lemma loss_all {I : Type*} [Fintype I] (hw : ∀ a, 0 ≤ w a)
    (P : I → A → A → Prop) {e : ℝ} (he : ∀ i, loss w (P i) ≤ e) :
    loss w (fun a b => ∀ i, P i a b) ≤ Fintype.card I * e := by
  calc
    _ ≤ pair w (fun a b => ∑ i, (1 : ℝ) * (if ¬ P i a b then 1 else 0)) := by
      apply pair_mono hw
      intro a b
      simp only [one_mul]
      split_ifs with h
      · exact sum_nonneg (fun i _ => by split <;> norm_num)
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
        have hc := single_le_sum (f := fun j => if ¬ P j a b then (1 : ℝ) else 0)
          (fun j _ => by split <;> norm_num) (mem_univ i)
        simpa only [ite_eq_left hi] using hc
    _ = ∑ i, loss w (P i) := by
      rw [pair_sum w (fun _ => 1) (fun i a b => if ¬ P i a b then 1 else 0)]
      simp only [loss, mass, one_mul]
      refine sum_congr rfl (fun i _ => congrArg (pair w) ?_)
      funext a b
      by_cases h : P i a b <;> simp [h]
    _ ≤ _ := by
      simpa only [card_univ, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun i => loss w (P i)) e (fun i _ => he i)

lemma mass_mono (hw : ∀ a, 0 ≤ w a) {P Q : A → A → Prop}
    (h : ∀ a b, P a b → Q a b) : mass w P ≤ mass w Q := by
  apply pair_mono hw
  intro a b
  by_cases hp : P a b
  · simp [hp, h a b hp]
  simp only [ite_eq_right hp]
  split <;> norm_num

end Events

section Moments

/-- Twice the ceiling used in the Markov estimate. -/
def order (L : ℝ) (d : ℕ) : ℕ := 2 * ⌈L / d⌉₊

lemma order_bounds (hL : 2 ≤ L) (hd : 2 ≤ d) :
    (order L d : ℝ) ≤ 2 * L ∧ 2 * L ≤ (order L d : ℝ) * d ∧
    (order L d : ℝ) * d ≤ 2 * L + 2 * d := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  have hc := Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ L by linarith) hd0.le)
  have hl := (div_le_iff₀ hd0).mp (Nat.le_ceil (L / d))
  have hu := mul_lt_mul_of_pos_right hc hd0
  rw [add_mul, div_mul_cancel₀ _ hd0.ne', one_mul] at hu
  have hh : L / d ≤ L / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hd'
  unfold order
  push_cast
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

/-- The high signed moment before the cells are exposed. -/
def Cross (w : A → ℝ) (L : ℝ) (d : ℕ) (B : A → A → ℝ) : Prop :=
  (1 / ((order L d).factorial : ℝ)) * pair w (fun a b => (B a b) ^ order L d)
    ≤ 1 + 10 * exp L

/-- The unsigned moment expansion consists of the equal-block contribution
and the remaining contributions. The estimates on products are averaged
lower bounds, so individual cumulants may have either sign. -/
theorem cross_of_mixed {I S : Type*} [Fintype I] [Fintype S] (L : ℝ) (d : ℕ)
    (f : I → A → A → ℝ) (c θ : I → ℝ) (hc : ∀ i, 0 ≤ c i) (hθ : ∀ i, |θ i| ≤ 1)
    (β : S → ℝ) (hβ : ∀ s, 0 ≤ β s) (rest : S → A → A → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hprod : ∀ p : Fin (order L d) → I, -δ ≤ pair w (fun a b => ∏ j, f (p j) a b))
    (hrest : ∀ s, -δ ≤ pair w (rest s))
    (hmoment : (1 / ((order L d).factorial : ℝ)) *
      pair w (fun a b => (∑ i, c i * f i a b) ^ order L d) +
      ∑ s, β s * pair w (rest s) ≤ 10 * exp L)
    (herr : (2 * (1 / ((order L d).factorial : ℝ)) *
      (∑ i, c i) ^ order L d + ∑ s, β s) * δ ≤ 1) :
    Cross w L d (fun a b => ∑ i, c i * θ i * f i a b) := by
  apply (signed_comparison w _ f c θ hc hθ _ (by positivity) β hβ rest hδ
    hprod hrest hmoment).trans
  exact (add_le_add_right herr _).trans_eq (add_comm _ _)

/-- The factorial and threshold in Markov's inequality contribute a factor
at most exp(-3 log(2) L). -/
lemma ratio (hL : 2 ≤ L) (hd : 2 ≤ d) :
    ((order L d).factorial : ℝ) / (4 ^ d * L) ^ order L d ≤
      exp (-(3 * log 2) * L) := by
  let k := order L d
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  obtain ⟨hk, hkl, _⟩ := order_bounds hL hd
  have hk' : 3 * L ≤ (k : ℝ) * (2 * d - 1) := by
    have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hd')
    change 2 * L ≤ (k : ℝ) * d at hkl
    linarith only [hm, hkl]
  have hf : (k.factorial : ℝ) ≤ (k : ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  apply (div_le_div_of_nonneg_right hf (by positivity : 0 ≤ (4 ^ d * L) ^ k)).trans
  rw [← div_pow]
  have he : 2 / (4 : ℝ)^d = exp (-((2 * d - 1) * log 2)) := by
    rw [sub_mul, one_mul, neg_sub, exp_sub, exp_log (by norm_num),
      mul_comm 2 (d : ℝ), mul_assoc, exp_natCast_mul,
      show 2 * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num,
      exp_log (by norm_num)]
    norm_num
  have ht : (k : ℝ) / (4 ^ d * L) ≤ 2 / 4 ^ d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm ((4 : ℝ) ^ d) L, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  refine (pow_le_pow_left₀ (by positivity) ht k).trans ?_
  rw [he, ← exp_natCast_mul, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hk' (show 0 ≤ log 2 by linarith [log_two_gt_d9])]

/-- Uniform bound for a single signed contraction. -/
theorem markov (hw : ∀ a, 0 ≤ w a) (hL : 2 ≤ L) (hd : 2 ≤ d)
    {B : A → A → ℝ} (h : Cross w L d B) :
    loss w (fun a b => |B a b| ≤ 4 ^ d * L) ≤ 11 * exp (-(3 * log 2 - 1) * L) := by
  let k := order L d
  let t := (4 : ℝ)^d * L
  have ht : 0 < t := by
    have : 0 < L := by linarith
    unfold t
    positivity
  have he : Even k := even_two_mul _
  have h1 : loss w (fun a b => |B a b| ≤ t) * t ^ k ≤
      pair w (fun a b => (B a b)^k) := by
    unfold loss mass pair
    simp only [sum_mul]
    refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
    rw [mul_assoc, ← he.pow_abs (B a b)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw a) (hw b))
    split
    · rename_i h'
      rw [one_mul]
      exact pow_le_pow_left₀ ht.le (not_le.mp h').le _
    rw [zero_mul]
    positivity
  have h2 : pair w (fun a b => (B a b)^k) ≤
      (11 * exp L) * k.factorial := by
    have h' : 1 / (k.factorial : ℝ) * pair w (fun a b => (B a b)^k) ≤
        1 + 10 * exp L := h
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (by linarith [one_le_exp (show 0 ≤ L by linarith)]) (by positivity))
  have h3 := (le_div_iff₀ (pow_pos ht k)).mpr (h1.trans h2)
  rw [mul_div_assoc] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left (ratio hL hd)
    (by positivity : 0 ≤ 11 * exp L)).trans_eq ?_)
  rw [mul_assoc, ← exp_add]
  ring_nf

end Moments

section Signs

def sign (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

/-- The signs can depend on the pair once every deterministic test has passed. -/
theorem absolute_sum {I : Type*} [Fintype I] {C : I → ℝ} {M : ℝ}
    (h : ∀ σ : I → Bool, |∑ i, sign (σ i) * C i| ≤ M) :
    ∑ i, |C i| ≤ M := by
  let σ := fun i => decide (0 ≤ C i)
  have he : ∀ i, sign (σ i) * C i = |C i| := by
    intro i
    by_cases hi : 0 ≤ C i
    · simp [sign, σ, hi, abs_of_nonneg hi]
    simp [sign, σ, hi, abs_of_neg (not_le.mp hi)]
  simpa only [he] using (le_abs_self _).trans (h σ)

def bern (x : ℝ) (b : Bool) : ℝ := (1 + sign b * x) / 2

lemma bern_sum (x : ℝ) : ∑ b, bern x b = 1 := by
  rw [Fintype.sum_bool]
  norm_num [bern, sign]
  ring

lemma bern_mean (x : ℝ) : ∑ b, bern x b * sign b = x := by
  rw [Fintype.sum_bool]
  norm_num [bern, sign]
  ring

/-- Product law on a single sign vector with prescribed means. -/
def prob (u : Fin r → ℝ) (v : Fin r → Bool) : ℝ := ∏ i, bern (u i) (v i)

lemma prob_nonneg {u : Fin r → ℝ} (hu : ∀ i, |u i| ≤ 1) (v : Fin r → Bool) :
    0 ≤ prob u v := by
  refine prod_nonneg (fun i _ => ?_)
  have h := abs_le.mp (hu i)
  cases v i <;> norm_num [bern, sign] <;> linarith

lemma prob_one (u : Fin r → ℝ) : ∑ v, prob u v = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun i b => bern (u i) b)]
  simp only [bern_sum, prod_const_one]

lemma prob_mean (u : Fin r → ℝ) (i : Fin r) :
    ∑ v, prob u v * sign (v i) = u i := by
  let f (j : Fin r) (b : Bool) := bern (u j) b * (if i = j then sign b else 1)
  have h : ∀ j, (∑ b, f j b) = if i = j then u j else 1 := by
    intro j
    by_cases hj : i = j
    · simp only [f, hj, ite_true, bern_mean]
    simp only [f, ite_eq_right hj, mul_one, bern_sum]
  calc
    _ = ∑ v : Fin r → Bool, ∏ j, f j (v j) := by
      apply sum_congr rfl
      intro v _
      simp only [f, prod_mul_distrib, Fintype.prod_ite_eq, prob]
    _ = _ := by rw [← Fintype.prod_sum]; simp only [h, Fintype.prod_ite_eq]

def test (σ : Fin d → Fin r → Bool) (I : Fin d → Fin r) : ℝ :=
  ∏ j, sign (σ j (I j))

def project (P : (Fin d → Fin r) → ℝ) (t : Fin r → ℝ) : ℝ :=
  ∑ I, (∏ j, t (I j)) * P I

/-- Use independent sign vectors for the different slots, even if a tuple
repeats a coordinate. The mean of each product is the desired monomial. -/
lemma cube (P : (Fin d → Fin r) → ℝ) {M : ℝ}
    (h : ∀ σ : Fin d → Fin r → Bool, |∑ I, test σ I * P I| ≤ M)
    (u : Fin r → ℝ) (hu : ∀ i, |u i| ≤ 1) : |project P u| ≤ M := by
  let p := fun σ : Fin d → Fin r → Bool => ∏ j, prob u (σ j)
  have hp : ∀ σ, 0 ≤ p σ := fun σ => prod_nonneg (fun _ _ => prob_nonneg hu _)
  have hs : ∑ σ, p σ = 1 := by
    unfold p
    rw [← Fintype.prod_sum (fun (_ : Fin d) v => prob u v)]
    simp [prob_one]
  have hm : ∀ I : Fin d → Fin r, ∑ σ, p σ * test σ I = ∏ j, u (I j) := by
    intro I
    simpa only [p, test, prob_mean, prod_mul_distrib] using
      (Fintype.prod_sum (fun (j : Fin d) v => prob u v * sign (v (I j)))).symm
  have he : project P u = ∑ σ, p σ * ∑ I, test σ I * P I := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm (s := (univ : Finset (Fin d → Fin r → Bool)))]
    simp only [← sum_mul, hm, project]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ σ, p σ * M := sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_nonneg (hp σ)]
      exact mul_le_mul_of_nonneg_left (h σ) (hp σ)
    _ = M := by rw [← sum_mul, hs, one_mul]

theorem rescale (P : (Fin d → Fin r) → ℝ) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (h : ∀ σ : Fin d → Fin r → Bool, |T ^ d * ∑ I, test σ I * P I| ≤ 4 ^ d * L)
    (t : Fin r → ℝ) (ht : ∀ i, |t i| ≤ R) :
    |project P t| ≤ L * (4 * R / T) ^ d := by
  let u := fun i => t i / R
  have hu : ∀ i, |u i| ≤ 1 := by
    intro i
    unfold u
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact ht i
  have h' : ∀ σ : Fin d → Fin r → Bool, |∑ I, test σ I * P I| ≤ 4 ^ d * L / T ^ d := by
    intro σ
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [abs_mul, abs_of_pos (pow_pos hT d)] using h σ
  have he : project P u = project P t / R ^ d := by
    unfold project u
    rw [sum_div]
    apply sum_congr rfl
    intro I _
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_mul_eq_mul_div]
  have hb := cube P h' u hu
  rw [he, abs_div, abs_of_pos (pow_pos hR d), div_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  rw [div_pow, mul_pow]
  ring

end Signs

section Budget

def diagLevel (r : ℕ) (lam : ℝ) : ℝ := 1000 * lam ^ 2 * (r : ℝ) ^ 2

def level (r : ℕ) (lam : ℝ) : ℝ := 1000 * lam ^ 2 * (r : ℝ) ^ 3

def cost (L : ℝ) : ℝ := 11 * exp (-(3 * log 2 - 1) * L)

lemma cost_nonneg (L : ℝ) : 0 ≤ cost L := by unfold cost; positivity

/-- This crude bound avoids a limiting argument for the three exceptional
sets. Each family will use at most one twelfth of the probability. -/
lemma small_cost {m p : ℝ} (hm : m ≤ exp p) (hp : 0 ≤ p) (h : p + 132 ≤ L) :
    m * cost L ≤ 1 / 12 := by
  have hL : 0 ≤ L := by linarith
  have ha : 1 ≤ 3 * log 2 - 1 := by linarith [log_two_gt_d9]
  have he : p + -(3 * log 2 - 1) * L ≤ -132 := by
    linarith [mul_le_mul_of_nonneg_right ha hL]
  apply (mul_le_mul_of_nonneg_right hm (cost_nonneg L)).trans
  unfold cost
  rw [mul_left_comm, ← exp_add]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 11)).trans
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [add_one_le_exp 132]

lemma pow_two_le (m : ℕ) : (2 : ℝ)^m ≤ exp m := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  simpa only [← exp_natCast_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h m

theorem budget {lam : ℝ} (hl : 1 ≤ lam) (hr : 2 ≤ r) :
    2 ≤ diagLevel r lam ∧ 2 ≤ level r lam ∧
    (r : ℝ) * cost (diagLevel r lam) ≤ 1 / 12 ∧
    2 ^ (r ^ 3) * cost (level r lam) ≤ 1 / 12 ∧
    ((2 * r ^ 2 : ℕ) : ℝ) * (2 ^ (r * (2 * r ^ 2)) * cost (level r lam)) ≤ 1 / 12 := by
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have h2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have h3 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  have h4 : 1000 * (r : ℝ) ^ 2 ≤ diagLevel r lam := by
    unfold diagLevel
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)) (by positivity)
  have h5 : 1000 * (r : ℝ) ^ 3 ≤ level r lam := by
    unfold level
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)) (by positivity)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · exact small_cost (show (r : ℝ) ≤ exp r by linarith [add_one_le_exp r])
      (by positivity) (by linarith)
  · apply small_cost (pow_two_le _) (by positivity)
    push_cast
    linarith
  · let n := 2 * r ^ 2
    have hn : (n : ℝ) ≤ exp n := by linarith [add_one_le_exp n]
    have hm : (n : ℝ) * 2 ^ (r * n) ≤ exp ((n : ℝ) + ((r * n : ℕ) : ℝ)) := by
      rw [exp_add]
      exact mul_le_mul hn (pow_two_le _) (by positivity) (by positivity)
    rw [← mul_assoc]
    apply small_cost hm (by positivity)
    unfold n
    push_cast
    linarith

end Budget

section Simultaneous

abbrev Triple (r : ℕ) := Fin r × Fin r × Fin r
abbrev Tuple (r d : ℕ) := Fin d → Fin r

variable {lam : ℝ} {V : A → A → Fin r → ℝ} {C : A → A → Triple r → ℝ}
  {P : A → A → (d : ℕ) → Tuple r d → ℝ}

/-- V is the diagonal variance, C is the third joint cumulant divided by six,
and P stores the factorial-normalised tensor of each order. -/
structure Tests (w : A → ℝ) (lam : ℝ) (V : A → A → Fin r → ℝ)
    (C : A → A → Triple r → ℝ) (P : A → A → (d : ℕ) → Tuple r d → ℝ) : Prop where
  diagonal : ∀ i, Cross w (diagLevel r lam) 2 (fun a b => (lam * r)^2 * V a b i / 2)
  cubic : ∀ σ : Triple r → Bool, Cross w (level r lam) 3
    (fun a b => (lam * r)^3 * ∑ I, sign (σ I) * C a b I)
  orders : ∀ d, 2 ≤ d → d ≤ 2 * r ^ 2 → ∀ σ : Fin d → Fin r → Bool,
    Cross w (level r lam) d (fun a b => (lam * r)^d * ∑ I, test σ I * P a b d I)

def Diagonal (lam : ℝ) (V : A → A → Fin r → ℝ) (a b : A) : Prop :=
  ∀ i, |(lam * r)^2 * V a b i / 2| ≤ 4 ^ 2 * diagLevel r lam

def Cubic (lam : ℝ) (C : A → A → Triple r → ℝ) (a b : A) : Prop :=
  ∀ σ : Triple r → Bool,
    |(lam * r)^3 * ∑ I, sign (σ I) * C a b I| ≤ 4 ^ 3 * level r lam

def Vertices (lam : ℝ) (P : A → A → (d : ℕ) → Tuple r d → ℝ) (d : ℕ) (a b : A) : Prop :=
  ∀ σ : Fin d → Fin r → Bool,
    |(lam * r)^d * ∑ I, test σ I * P a b d I| ≤ 4 ^ d * level r lam

def Orders (lam : ℝ) (P : A → A → (d : ℕ) → Tuple r d → ℝ) (a b : A) : Prop :=
  ∀ d : ↥(Icc 2 (2 * r ^ 2)), Vertices lam P d.val a b

/-- The three union bounds, with 2^(r³) independent cubic signs and
2^(rd) choices of slot-wise signs at order d. -/
theorem exceptional (hw : ∀ a, 0 ≤ w a) (hl : 1 ≤ lam) (hr : 2 ≤ r)
    (h : Tests w lam V C P) :
    loss w (Diagonal lam V) ≤ 1 / 12 ∧ loss w (Cubic lam C) ≤ 1 / 12 ∧
    loss w (Orders lam P) ≤ 1 / 12 := by
  obtain ⟨hL₁,hL,h₁,h₂,h₃⟩ := budget hl hr
  refine ⟨?_,?_,?_⟩
  · have h' := loss_all hw
      (fun i a b => |(lam * r)^2 * V a b i / 2| ≤ 4 ^ 2 * diagLevel r lam)
      (fun i => markov hw hL₁ le_rfl (h.diagonal i))
    rw [Fintype.card_fin] at h'
    exact h'.trans h₁
  · have h' := loss_all hw
      (fun (σ : Triple r → Bool) a b =>
        |(lam * r)^3 * ∑ I, sign (σ I) * C a b I| ≤ 4 ^ 3 * level r lam)
      (fun σ => markov hw hL (by decide) (h.cubic σ))
    have hc : Fintype.card (Triple r → Bool) = 2 ^ (r ^ 3) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Triple, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hc, Nat.cast_pow, Nat.cast_ofNat] at h'
    exact h'.trans h₂
  · let n := 2 * r ^ 2
    have hd : ∀ d : ↥(Icc 2 n), loss w (Vertices lam P d.val) ≤
        (2 : ℝ) ^ (r * n) * cost (level r lam) := by
      intro d
      obtain ⟨hd₁, hd₂⟩ := mem_Icc.mp d.property
      have h' := loss_all hw
        (fun (σ : Fin d.val → Fin r → Bool) a b =>
          |(lam * r)^d.val * ∑ I, test σ I * P a b d.val I| ≤
            4 ^ d.val * level r lam)
        (fun σ => markov hw hL hd₁ (h.orders d.val hd₁ hd₂ σ))
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hd₂)) (cost_nonneg _))
    have h' := loss_all hw (fun d : ↥(Icc 2 n) => Vertices lam P d.val) hd
    rw [Fintype.card_coe, Nat.card_Icc] at h'
    have hn : ((n + 1 - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n + 1 - 2 ≤ n by omega)
    exact h'.trans ((mul_le_mul_of_nonneg_right hn
      (mul_nonneg (by positivity) (cost_nonneg _))).trans h₃)

omit [Fintype A] in
lemma diagonal_bound (hl : 1 ≤ lam) (hr : 2 ≤ r) {a b : A} (h : Diagonal lam V a b) :
    ∀ i, V a b i ≤ 32000 := by
  intro i
  have hT : 0 < lam * (r : ℝ) := mul_pos (by linarith) (by exact_mod_cast (show 0 < r by omega))
  have hh := (le_abs_self _).trans (h i)
  unfold diagLevel at hh
  apply le_of_mul_le_mul_left _ (pow_pos hT 2)
  linarith only [hh]

omit [Fintype A] in
lemma cubic_bound (hl : 1 ≤ lam) (hr : 2 ≤ r) {a b : A} (h : Cubic lam C a b) :
    ∑ I, |C a b I| ≤ 64000 / lam := by
  have hl' : 0 < lam := by linarith
  have hT : 0 < lam * (r : ℝ) := mul_pos hl' (by exact_mod_cast (show 0 < r by omega))
  apply absolute_sum
  intro σ
  apply le_of_mul_le_mul_left _ (pow_pos hT 3)
  have hh := h σ
  rw [abs_mul, abs_of_pos (pow_pos hT 3)] at hh
  refine hh.trans_eq ?_
  unfold level
  field_simp
  ring

/-- No sign, tensor order or frequency is fixed when this event is sampled. -/
def Good (mean : A → A → Prop) (lam : ℝ) (V : A → A → Fin r → ℝ)
    (C : A → A → Triple r → ℝ) (P : A → A → (d : ℕ) → Tuple r d → ℝ) (a b : A) : Prop :=
  mean a b ∧ (∀ i, V a b i ≤ 32000) ∧ (∑ I, |C a b I| ≤ 64000 / lam) ∧
  ∀ d, 2 ≤ d → d ≤ 2 * r ^ 2 → ∀ R : ℝ, 0 < R → ∀ t : Fin r → ℝ, (∀ i, |t i| ≤ R) →
    |project (P a b d) t| ≤ level r lam * (4 * R / (lam * r)) ^ d

theorem retain_tests (hw : ∀ a, 0 ≤ w a) (hl : 1 ≤ lam) (hr : 2 ≤ r)
    (mean : A → A → Prop) (h : Tests w lam V C P) :
    mass w mean - 1 / 4 ≤ mass w (Good mean lam V C P) := by
  obtain ⟨h₁,h₂,h₃⟩ := exceptional hw hl hr h
  let D := Diagonal lam V
  let E := Cubic lam C
  let F := Orders lam P
  have h₁' := retain hw mean D
  have h₂' := retain hw (fun a b => mean a b ∧ D a b) E
  have h₃' := retain hw (fun a b => (mean a b ∧ D a b) ∧ E a b) F
  have hb : mass w mean - 1 / 4 ≤ mass w (fun a b => ((mean a b ∧ D a b) ∧ E a b) ∧ F a b) := by
    unfold D E F at *
    linarith only [h₁,h₂,h₃,h₁',h₂',h₃']
  apply hb.trans
  apply mass_mono hw
  rintro a b ⟨⟨⟨ha, hd⟩, he⟩, hf⟩
  refine ⟨ha, diagonal_bound hl hr hd, cubic_bound hl hr he, ?_⟩
  intro d hd₁ hd₂ R hR t ht
  have hT : 0 < lam * (r : ℝ) := mul_pos (by linarith) (by exact_mod_cast (show 0 < r by omega))
  exact rescale _ hT hR (hf ⟨d,mem_Icc.mpr ⟨hd₁,hd₂⟩⟩) t ht

theorem simultaneous (hw : ∀ a, 0 ≤ w a) (hl : 1 ≤ lam) (hr : 2 ≤ r)
    (mean : A → A → Prop) (hm : 3 / 4 ≤ mass w mean) (h : Tests w lam V C P) :
    1 / 2 ≤ mass w (Good mean lam V C P) :=
  le_trans (by linarith only [hm]) (retain_tests hw hl hr mean h)

/-- A finite set of pairs before the separate restriction to large cells. -/
theorem good_pairs (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hl : 1 ≤ lam) (hr : 2 ≤ r) (h : Tests w lam V C P) :
    ∃ G : Finset (A × A), 3 / 4 ≤ (∑ c ∈ G, w c.1 * w c.2) ∧
      ∀ c ∈ G, Good (fun _ _ => True) lam V C P c.1 c.2 := by
  let U : A → A → Prop := fun _ _ => True
  have hu : mass w U = 1 := by simp [mass, pair, U, ← mul_sum, hw1]
  let F := Good U lam V C P
  refine ⟨univ.filter (fun c : A × A => F c.1 c.2), ?_, fun c hc => (mem_filter.mp hc).2⟩
  have hm : 3 / 4 ≤ mass w F := le_trans (by linarith only [hu]) (retain_tests hw hl hr U h)
  rw [sum_filter, Fintype.sum_prod_type]
  unfold mass pair at hm
  refine hm.trans_eq ?_
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  by_cases hf : F a b <;> simp [hf]

end Simultaneous

end MR.Norms
end
end

/-! # Characteristic -/
section
/-!
# Taylor comparison for the characteristic function

The scalar random variable below is the frequency projection of the centred
conditional vector. The matching of finitely many Taylor coefficients is the
moment–cumulant identity required by this argument.
-/
open Finset MeasureTheory
open scoped Real ComplexConjugate

noncomputable section
namespace MR.Characteristic

/-- Parametrising the imaginary segment by a real variable. -/
def segment (u : ℝ) (t : ℝ) : ℂ := Complex.exp (t * (u * Complex.I : ℂ))

lemma segment_deriv (u : ℝ) (n : ℕ) :
    iteratedDeriv n (segment u) =
      fun t => segment u t * (u * Complex.I : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (((hasDerivAt_id' t).ofReal_comp.mul_const
      (u * Complex.I : ℂ)).cexp.mul_const ((u * Complex.I : ℂ) ^ n)).deriv
    unfold segment
    rw [h]
    simp only [Complex.ofReal_one, one_mul, pow_succ]
    ring

lemma segment_smooth (u : ℝ) (n : ℕ) : ContDiff ℝ n (segment u) := by
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma segment_within (u : ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    iteratedDerivWithin n (segment u) (Set.uIcc (0 : ℝ) 1) t =
      segment u t * (u * Complex.I : ℂ) ^ n := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (segment_smooth u n).contDiffAt ht, segment_deriv]

/-- Exact Taylor remainder. No exponential loss in the real argument u. -/
theorem imaginary_remainder (u : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖Complex.exp (u * Complex.I) -
      ∑ j ∈ range n, (u * Complex.I : ℂ) ^ j / j.factorial‖ ≤
        |u| ^ n / n.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht : taylorWithinEval (segment u) k (Set.uIcc (0 : ℝ) 1) 0 1 =
      ∑ j ∈ range (k + 1), (u * Complex.I : ℂ) ^ j / j.factorial := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [segment_within u j 0 Set.left_mem_uIcc, Complex.real_smul]
    simp [segment, div_eq_mul_inv, mul_comm]
  have he := taylor_integral_remainder (x₀ := 0) (x := 1) (n := k) (f := segment u)
    (segment_smooth u (k + 1)).contDiffOn
  have h1 : segment u 1 = Complex.exp (u * Complex.I) := by simp [segment]
  rw [← ht, ← h1, he]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1, (1 - t) ^ k / k.factorial * |u| ^ (k + 1) := by
      apply intervalIntegral.integral_congr
      intro t ht'
      dsimp only
      rw [segment_within u (k + 1) t ht']
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht' :
        t ∈ Set.Icc (0 : ℝ) 1).2)
      have hseg : ‖segment u t‖ = 1 := by
        unfold segment
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, hseg, one_mul,
        norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ = |u| ^ (k + 1) / ↑(k + 1).factorial := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ k) 1, integral_pow,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      simp only [sub_zero, sub_self, one_pow, zero_pow (Nat.succ_ne_zero k)]
      field_simp

def coeff (F : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j F 0 / j.factorial

def truncated (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, coeff F j * Complex.I ^ j

/-- Cauchy's estimate on the circle of radius two. -/
lemma coeff_bound {F : ℂ → ℂ} (hf : Differentiable ℂ F) {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 2 → ‖F z‖ ≤ C) (j : ℕ) :
    ‖coeff F j‖ ≤ C / 2 ^ j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := C) j (by norm_num : (0 : ℝ) < 2) hf.diffContOnCl
    (by intro z hz; exact hC z (by simpa using hz))
  unfold coeff
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

theorem analytic_remainder {F : ℂ → ℂ} (hf : Differentiable ℂ F) {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = 2 → ‖F z‖ ≤ C) (n : ℕ) :
    ‖F Complex.I - truncated F n‖ ≤ C / 2 ^ n * 2 := by
  have hs : HasSum (fun j => coeff F j * Complex.I ^ j) (F Complex.I) := by
    apply (Complex.hasSum_taylorSeries_of_entire hf 0 Complex.I).congr_fun
    intro j
    simp only [coeff, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  have ht := (hasSum_nat_add_iff' n).mpr hs
  apply ht.norm_le_of_bounded (hasSum_geometric_two.mul_left (C / 2 ^ n))
  intro j
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  refine (coeff_bound hf hC (j + n)).trans_eq ?_
  rw [pow_add, div_pow, one_pow]
  ring

variable {Ω : Type*}

/-- Weighted characteristic function evaluated at a projection u. -/
def phi (s : Finset Ω) (w u : Ω → ℝ) : ℂ :=
  ∑ x ∈ s, (w x : ℂ) * Complex.exp (u x * Complex.I)

def moment (s : Finset Ω) (w u : Ω → ℝ) (j : ℕ) : ℝ :=
  ∑ x ∈ s, w x * (u x ^ j / j.factorial)

/-- This is the finite moment–cumulant identity when F is exp(Q). -/
def Matches (s : Finset Ω) (w u : Ω → ℝ) (F : ℂ → ℂ) (n : ℕ) : Prop :=
  ∀ j ≤ n, coeff F j = (moment s w u j : ℂ)

theorem average_truncated {s : Finset Ω} {w u : Ω → ℝ} {F : ℂ → ℂ} {n : ℕ}
    (hm : Matches s w u F n) :
    truncated F n = ∑ x ∈ s, (w x : ℂ) *
      ∑ j ∈ range n, (u x * Complex.I : ℂ) ^ j / j.factorial := by
  unfold truncated
  simp_rw [mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun j hj => ?_
  rw [hm j (mem_range.mp hj).le]
  unfold moment
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  ring

theorem even_remainder {s : Finset Ω} {w u : Ω → ℝ} {F : ℂ → ℂ} {n : ℕ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 0 < n) (he : Even n) (hm : Matches s w u F n) :
    ‖phi s w u - truncated F n‖ ≤ ‖coeff F n‖ := by
  rw [average_truncated hm, hm n le_rfl, Complex.norm_real, Real.norm_eq_abs]
  unfold phi moment
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (le_abs_self _))
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (hw x hx), ← he.pow_abs (u x)]
  exact mul_le_mul_of_nonneg_left (imaginary_remainder (u x) hn) (hw x hx)

/-- The two remainders cost one and two times the coefficient bound. -/
theorem characteristic_approx {s : Finset Ω} {w u : Ω → ℝ} {F : ℂ → ℂ} {n : ℕ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 0 < n) (he : Even n) (hm : Matches s w u F n)
    (hf : Differentiable ℂ F) {C : ℝ} (hC : ∀ z : ℂ, ‖z‖ = 2 → ‖F z‖ ≤ C) :
    ‖phi s w u - F Complex.I‖ ≤ 3 * C / 2 ^ n := by
  have h1 := (even_remainder hw hn he hm).trans (coeff_bound hf hC n)
  have h2 := analytic_remainder hf hC n
  have h := norm_sub_le_of_le h1 h2
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans_eq (by ring)

/-- Terms of the truncated cumulant series from m through n. -/
def series (P : ℕ → ℝ) (m n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Ico m (n + 1), (P j : ℂ) * z ^ j

def model (P : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ := Complex.exp (series P 2 n z)

theorem entire (P : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (model P n) := by
  unfold model series
  fun_prop

theorem series_bound {P : ℕ → ℝ} {L a : ℝ} {m n : ℕ} {z : ℂ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hz : a * ‖z‖ < 1)
    (hp : ∀ j, m ≤ j → j ≤ n → |P j| ≤ L * a ^ j) :
    ‖series P m n z‖ ≤ L * (a * ‖z‖) ^ m / (1 - a * ‖z‖) := by
  let q := a * ‖z‖
  have hq : 0 ≤ q := mul_nonneg ha (norm_nonneg _)
  have hs := hasSum_geometric_of_lt_one hq hz
  unfold series
  calc
    _ ≤ ∑ j ∈ Ico m (n + 1), ‖(P j : ℂ) * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Ico m (n + 1), L * q ^ j := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h1, h2⟩ := mem_Ico.mp hj
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      unfold q
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp j h1 (Nat.le_of_lt_succ h2)) (by positivity)
    _ = L * q ^ m * ∑ j ∈ range (n + 1 - m), q ^ j := by
      rw [sum_Ico_eq_sum_range, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_assoc]
    _ ≤ L * q ^ m * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_left ((hs.summable.sum_le_tsum _
        (fun _ _ => pow_nonneg hq _)).trans_eq hs.tsum_eq) (by positivity)
    _ = L * (a * ‖z‖) ^ m / (1 - a * ‖z‖) := by rw [div_eq_mul_inv]

theorem circle_bound {P : ℕ → ℝ} {L a : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (h2 : a * 2 < 1)
    (hp : ∀ j, 2 ≤ j → j ≤ n → |P j| ≤ L * a ^ j) :
    ∀ z : ℂ, ‖z‖ = 2 → ‖model P n z‖ ≤ Real.exp (L * (a * 2) ^ 2 / (1 - a * 2)) := by
  intro z hz
  unfold model
  rw [Complex.norm_exp, Real.exp_le_exp]
  apply (Complex.re_le_norm _).trans
  have h := series_bound (z := z) hL ha (by rwa [hz]) hp
  rwa [hz] at h

lemma split_series (P : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    series P 2 n Complex.I = -(P 2 : ℂ) + (↑(-P 3) * Complex.I) +
      series P 4 n Complex.I := by
  unfold series
  rw [← sum_Ico_consecutive _ (show 2 ≤ (4 : ℕ) by omega) (show 4 ≤ n + 1 by omega)]
  have hsmall : Ico 2 (4 : ℕ) = {2, 3} := by decide
  rw [hsmall, sum_insert (by decide), sum_singleton, Complex.I_sq, pow_succ, Complex.I_sq]
  push_cast
  ring

/-- Unnormalised moments of the projection. -/
def raw (s : Finset Ω) (w u : Ω → ℝ) (j : ℕ) : ℝ := ∑ x ∈ s, w x * u x ^ j

/-- The ordinary recursive moment–cumulant relation for coefficients P j = κⱼ/j!.
The first block contains the distinguished label. There are j choose i ways
to choose the i labels outside this block. -/
def Recurrence (s : Finset Ω) (w u : Ω → ℝ) (P : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ j < n, raw s w u (j + 1) = ∑ i ∈ range (j + 1),
    (j.choose i : ℝ) * raw s w u i * ((↑(j - i + 1).factorial : ℝ) * P (j - i + 1))

lemma series_deriv (P : ℕ → ℝ) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hc : P 1 = 0) :
    iteratedDeriv j (series P 2 n) 0 = (j.factorial : ℂ) * P j := by
  let f := fun (k : ℕ) (z : ℂ) => (P k : ℂ) * z ^ k
  have he : series P 2 n = ∑ k ∈ Ico 2 (n + 1), f k := by
    funext z
    simp [series, f]
  have hs : ∀ k ∈ Ico 2 (n + 1), ContDiffAt ℂ (↑j) (f k) 0 := by
    intro k _
    unfold f
    fun_prop
  have hterm : ∀ k, iteratedDeriv j (f k) 0 =
      (P k : ℂ) * ((k.descFactorial j : ℂ) * 0 ^ (k - j)) := by
    intro k
    unfold f
    rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]
  rw [he, iteratedDeriv_sum hs, sum_eq_single j]
  · rw [hterm, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, mul_comm]
  · intro k _ hkj
    rw [hterm]
    rcases lt_or_gt_of_ne hkj with h | h
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
    · simp [zero_pow (Nat.sub_pos_of_lt h).ne']
  · intro hj'
    have : j = 1 := by
      simp only [mem_Ico, not_and] at hj'
      omega
    rw [hterm, this, hc]
    simp

lemma deriv_model (P : ℕ → ℝ) (n : ℕ) :
    deriv (model P n) = model P n * deriv (series P 2 n) := by
  funext z
  have h : Differentiable ℂ (series P 2 n) := by unfold series; fun_prop
  exact (h z).hasDerivAt.cexp.deriv

theorem model_derivs {s : Finset Ω} {w u : Ω → ℝ} {P : ℕ → ℝ} {n : ℕ}
    (hw : ∑ x ∈ s, w x = 1) (hc : P 1 = 0) (hr : Recurrence s w u P n) :
    ∀ j ≤ n, iteratedDeriv j (model P n) 0 = (raw s w u j : ℂ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    cases j with
    | zero =>
      have h0 : series P 2 n 0 = 0 := by
        apply sum_eq_zero
        intro i hi
        have h := (mem_Ico.mp hi).1
        simp [zero_pow (show i ≠ 0 by omega)]
      simp [model, raw, h0, hw]
    | succ j =>
      have hq : Differentiable ℂ (series P 2 n) := by unfold series; fun_prop
      rw [iteratedDeriv_succ', deriv_model, iteratedDeriv_mul
        (entire P n).contDiff.contDiffAt hq.deriv.contDiff.contDiffAt, hr j (by omega)]
      push_cast
      refine sum_congr rfl fun i hi => ?_
      have hij := mem_range.mp hi
      rw [ih i hij (by omega), ← iteratedDeriv_succ', series_deriv P (by omega)
        (by omega) hc]

/-- Prove agreement of the Taylor coefficients, with no analyticity assumption
on a logarithm of a characteristic function. -/
theorem match_of_recurrence {s : Finset Ω} {w u : Ω → ℝ} {P : ℕ → ℝ} {n : ℕ}
    (hw : ∑ x ∈ s, w x = 1) (hc : P 1 = 0) (hr : Recurrence s w u P n) :
    Matches s w u (model P n) n := by
  intro j hj
  unfold coeff
  rw [model_derivs hw hc hr j hj]
  unfold raw moment
  simp_rw [← mul_div_assoc, ← sum_div]
  push_cast
  rfl

/-- Removing the Gaussian factor leaves only the cubic phase and the terms
of order at least four. -/
lemma factor_model (P : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (Real.exp (P 2) : ℂ) * model P n Complex.I =
      Complex.exp (↑(-P 3) * Complex.I) * Complex.exp (series P 4 n Complex.I) := by
  unfold model
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, split_series P hn]
  congr 1
  ring

/-- Relative comparison at a single frequency. Here a = 4‖t‖∞/T. -/
theorem relative_phi {s : Finset Ω} {w u : Ω → ℝ} {n : ℕ} {P : ℕ → ℝ} {L a : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 3 ≤ n) (he : Even n)
    (hm : Matches s w u (model P n) n)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (h2 : a * 2 < 1)
    (hp : ∀ j, 2 ≤ j → j ≤ n → |P j| ≤ L * a ^ j)
    (h4 : L * a ^ 4 / (1 - a) ≤ 1) :
    ‖(Real.exp (P 2) : ℂ) * phi s w u - Complex.exp (↑(-P 3) * Complex.I)‖ ≤
      Real.exp (P 2) * (3 * Real.exp (L * (a * 2) ^ 2 / (1 - a * 2)) / 2 ^ n) +
        2 * (L * a ^ 4 / (1 - a)) := by
  have hmain := characteristic_approx hw (by omega) he hm (entire P n)
    (circle_bound hL ha h2 hp)
  have htail : ‖series P 4 n Complex.I‖ ≤ L * a ^ 4 / (1 - a) := by
    have h := series_bound (m := 4) (n := n) (z := Complex.I) hL ha
      (by rw [Complex.norm_I]; linarith) (fun j hj => hp j (by omega))
    simpa using h
  let A := (Real.exp (P 2) : ℂ)
  let B := Complex.exp (↑(-P 3) * Complex.I)
  have hA : ‖A * (phi s w u - model P n Complex.I)‖ ≤
      Real.exp (P 2) * (3 * Real.exp (L * (a * 2) ^ 2 / (1 - a * 2)) / 2 ^ n) := by
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
  have hB : ‖A * model P n Complex.I - B‖ ≤ 2 * (L * a ^ 4 / (1 - a)) := by
    unfold A B
    rw [factor_model P hn, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (Complex.norm_exp_sub_one_le (htail.trans h4)).trans
      (mul_le_mul_of_nonneg_left htail (by norm_num))
  rw [mul_sub] at hA
  have hh := norm_add_le_of_le hA hB
  rw [sub_add_sub_cancel] at hh
  exact hh

/-- The real projection is precisely the quantity integrated in the symmetric
Fourier test. -/
theorem real_relative {s : Finset Ω} {w u : Ω → ℝ} {n : ℕ} {P : ℕ → ℝ} {L a : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hn : 3 ≤ n) (he : Even n)
    (hm : Matches s w u (model P n) n)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (h2 : a * 2 < 1)
    (hp : ∀ j, 2 ≤ j → j ≤ n → |P j| ≤ L * a ^ j)
    (h4 : L * a ^ 4 / (1 - a) ≤ 1) :
    |Real.exp (P 2) * (∑ x ∈ s, w x * Real.cos (u x)) - Real.cos (P 3)| ≤
      Real.exp (P 2) * (3 * Real.exp (L * (a * 2) ^ 2 / (1 - a * 2)) / 2 ^ n) +
        2 * (L * a ^ 4 / (1 - a)) := by
  have h := (Complex.abs_re_le_norm _).trans (relative_phi hw hn he hm hL ha h2 hp h4)
  simpa only [phi, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg] using h

/-- Recursive definition of the factorial-normalised scalar cumulants.
The summation omits zero to keep the definition well-founded. -/
def scalar (s : Finset Ω) (w u : Ω → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
    (raw s w u (j + 1) - ∑ i ∈ ((range (j + 1)).erase 0).attach,
      (j.choose i.val : ℝ) * raw s w u i.val *
        ((↑(j - i.val + 1).factorial : ℝ) * scalar s w u (j - i.val + 1))) /
      (↑(j + 1).factorial : ℝ)
termination_by n => n
decreasing_by
  have h := (mem_erase.mp i.property).1
  have hu := mem_range.mp (mem_erase.mp i.property).2
  omega

lemma scalar_step (s : Finset Ω) (w u : Ω → ℝ) (j : ℕ) :
    scalar s w u (j + 1) =
      (raw s w u (j + 1) - ∑ i ∈ (range (j + 1)).erase 0,
        (j.choose i : ℝ) * raw s w u i *
          ((↑(j - i + 1).factorial : ℝ) * scalar s w u (j - i + 1))) /
          (↑(j + 1).factorial : ℝ) := by
    rw [scalar, sum_attach ((range (j + 1)).erase 0) (fun i =>
      (j.choose i : ℝ) * raw s w u i * ((↑(j - i + 1).factorial : ℝ) * scalar s w u (j - i + 1)))]

lemma raw_zero {s : Finset Ω} {w u : Ω → ℝ} (hw : ∑ x ∈ s, w x = 1) :
    raw s w u 0 = 1 := by simp [raw, hw]

theorem scalar_recurrence {s : Finset Ω} {w u : Ω → ℝ} (hw : ∑ x ∈ s, w x = 1) (n : ℕ) :
    Recurrence s w u (scalar s w u) n := by
  intro j _
  rw [← add_sum_erase _ _ (show 0 ∈ range (j + 1) by simp)]
  rw [raw_zero hw, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, Nat.sub_zero]
  rw [scalar_step, mul_div_cancel₀ _ (by positivity), sub_add_cancel]

lemma scalar_one {s : Finset Ω} {w u : Ω → ℝ} (hc : raw s w u 1 = 0) :
    scalar s w u 1 = 0 := by
  rw [scalar_step s w u 0, show (range (0 + 1)).erase 0 = ∅ by decide]
  simp [hc]

lemma scalar_two {s : Finset Ω} {w u : Ω → ℝ} (hc : raw s w u 1 = 0) :
    scalar s w u 2 = raw s w u 2 / 2 := by
  rw [scalar_step s w u 1, show (range (1 + 1)).erase 0 = {1} by decide]
  norm_num [hc, Nat.factorial]

lemma scalar_three {s : Finset Ω} {w u : Ω → ℝ} (hc : raw s w u 1 = 0) :
    scalar s w u 3 = raw s w u 3 / 6 := by
  rw [scalar_step s w u 2, show (range (2 + 1)).erase 0 = {1, 2} by decide]
  norm_num [hc, scalar_one hc, Nat.factorial]

/-- Relative characteristic-function estimate with no matching hypothesis.
For each centred finite law, only estimates on the recursively defined
normalised cumulants and the numerical scales are needed. In the paper
M = r^(3/2), a = 4R/T, n = 2r². -/
theorem characteristic_estimate {s : Finset Ω} {w u : Ω → ℝ} {n : ℕ}
    {L a M : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hc : raw s w u 1 = 0) (hn : 3 ≤ n) (he : Even n)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (h2 : a * 2 < 1)
    (hp : ∀ j, 2 ≤ j → j ≤ n → |scalar s w u j| ≤ L * a ^ j)
    (hM : L * (a * 2) ^ 2 / (1 - a * 2) ≤ M) (h4 : L * a ^ 4 / (1 - a) ≤ 1) :
    ‖(Real.exp (raw s w u 2 / 2) : ℂ) * phi s w u -
        Complex.exp (↑(-(raw s w u 3 / 6)) * Complex.I)‖ ≤
      3 * Real.exp (2 * M) / 2 ^ n + 2 * (L * a ^ 4 / (1 - a)) := by
  have hm := match_of_recurrence hw1 (scalar_one hc) (scalar_recurrence hw1 n)
  have h := relative_phi hw hn he hm hL ha h2 hp h4
  rw [← scalar_two hc, ← scalar_three hc]
  refine h.trans (add_le_add_left ?_ _)
  have hlow : scalar s w u 2 ≤ M := by
    apply le_trans ((le_abs_self _).trans (hp 2 le_rfl (by omega)))
    apply le_trans _ hM
    rw [le_div_iff₀ (by linarith : 0 < 1 - a * 2)]
    have hpos : 0 ≤ L * a ^ 2 * (3 + a * 2) := by positivity
    linarith only [hpos]
  rw [← mul_div_assoc, mul_left_comm _ (3 : ℝ), ← Real.exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith)) (by norm_num)) (by positivity)

/-- Real part of the estimate, in the normalisation used on the Fourier cube. -/
theorem cosine_estimate {s : Finset Ω} {w u : Ω → ℝ} {n : ℕ}
    {L a M : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hc : raw s w u 1 = 0) (hn : 3 ≤ n) (he : Even n)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (h2 : a * 2 < 1)
    (hp : ∀ j, 2 ≤ j → j ≤ n → |scalar s w u j| ≤ L * a ^ j)
    (hM : L * (a * 2) ^ 2 / (1 - a * 2) ≤ M) (h4 : L * a ^ 4 / (1 - a) ≤ 1) :
    |Real.exp (raw s w u 2 / 2) * (∑ x ∈ s, w x * Real.cos (u x)) -
        Real.cos (raw s w u 3 / 6)| ≤
      3 * Real.exp (2 * M) / 2 ^ n + 2 * (L * a ^ 4 / (1 - a)) := by
  have h := (Complex.abs_re_le_norm _).trans
    (characteristic_estimate hw hw1 hc hn he hL ha h2 hp hM h4)
  simpa only [phi, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum, Complex.exp_ofReal_mul_I_re, Real.cos_neg] using h

/-- Concrete powers used in the large-r cube. The relation R⁵ = r avoids
fractional-power notation and has the unique positive solution r^(1/5). -/
lemma parameter_bounds {R lam : ℝ} {r : ℕ} (hR : 1000000 ≤ R)
    (hr : R ^ 5 = (r : ℝ)) (hl : 1 ≤ lam) :
    let a := 4 * R / (lam * r)
    let L := 1000 * lam ^ 2 * (r : ℝ) ^ 3
    0 ≤ a ∧ a * 2 < 1 ∧ L * (a * 2) ^ 2 / (1 - a * 2) ≤ 128000 * R ^ 7 ∧
      L * a ^ 4 / (1 - a) ≤ 512000 / R := by
  have hR0 : 0 < R := by linarith
  have hl0 : 0 < lam := by linarith
  rw [← hr]
  let a := 4 * R / (lam * R ^ 5)
  let L := 1000 * lam ^ 2 * (R ^ 5) ^ 3
  have ha : 0 ≤ a := by unfold a; positivity
  have ha4 : a ≤ 1 / 4 := by
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4 : 16 ≤ R ^ 4 := by
      have := pow_le_pow_right₀ (show 1 ≤ R by linarith) (by decide : 1 ≤ 4)
      rw [pow_one] at this
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hR0.le
    have h6 := mul_le_mul_of_nonneg_right hl (show 0 ≤ R ^ 5 by positivity)
    linarith only [h5, h6]
  have hc : L * (a * 2) ^ 2 = 64000 * R ^ 7 := by
    unfold L a
    field_simp
    ring
  have hd : L * a ^ 4 = 256000 / (lam ^ 2 * R) := by
    unfold L a
    field_simp
    ring
  refine ⟨ha, show a * 2 < 1 by linarith, ?_, ?_⟩
  · change L * (a * 2) ^ 2 / (1 - a * 2) ≤ 128000 * R ^ 7
    rw [hc, div_le_iff₀ (by linarith : 0 < 1 - a * 2)]
    linarith only [mul_le_mul_of_nonneg_right ha4 (show 0 ≤ R ^ 7 by positivity)]
  · change L * a ^ 4 / (1 - a) ≤ 512000 / R
    rw [hd, div_le_iff₀ (by linarith : 0 < 1 - a)]
    have hlow : R ≤ lam ^ 2 * R :=
      le_mul_of_one_le_left hR0.le (one_le_pow₀ hl)
    apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 256000) hR0 hlow)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hR0]
    linarith

lemma exponential_tail {R : ℝ} {r : ℕ} (hR : 1000000 ≤ R)
    (hr : R ^ 5 = (r : ℝ)) :
    3 * Real.exp (2 * (128000 * R ^ 7)) / 2 ^ (2 * r ^ 2) ≤ 1 / R := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hpow : 512000 ≤ R ^ 3 := by
    have := pow_le_pow_right₀ hR1 (by decide : 1 ≤ 3)
    rw [pow_one] at this
    linarith
  have h1 : 2 * (128000 * R ^ 7) ≤ ((r ^ 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, ← hr, ← pow_mul]
    have hlog : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ R ^ (5 * 2)))
    rw [show 5 * 2 = (3 + 7 : ℕ) by decide, pow_add]
    linarith only [mul_le_mul_of_nonneg_right hpow (show 0 ≤ R ^ 7 by positivity)]
  have h2 : Real.exp (2 * (128000 * R ^ 7)) ≤ 2 ^ (r ^ 2) := by
    have h := Real.exp_le_exp.mpr h1
    rwa [Real.exp_natCast_mul, Real.exp_log (by norm_num)] at h
  have h3 : 3 * R ≤ 2 ^ (r ^ 2) := by
    have h := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) (r ^ 2)
    rw [Nat.cast_pow, ← hr, ← pow_mul, one_add_one_eq_two] at h
    have h' := pow_le_pow_right₀ hR1 (by decide : 2 ≤ 10)
    rw [show 5 * 2 = (10 : ℕ) by decide, mul_one] at h
    have h'' := mul_le_mul_of_nonneg_right hR hR0.le
    linarith only [h, h', h'', hR0]
  rw [div_le_div_iff₀ (by positivity) hR0, two_mul (r ^ 2), pow_add, one_mul, mul_right_comm]
  exact mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)

/-- Explicit relative error throughout the frequency cube. -/
theorem cube_rate {s : Finset Ω} {w u : Ω → ℝ} {r : ℕ} {R lam : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hc : raw s w u 1 = 0) (hr2 : 2 ≤ r) (hR : 1000000 ≤ R)
    (hr : R ^ 5 = (r : ℝ)) (hl : 1 ≤ lam)
    (hp : ∀ j, 2 ≤ j → j ≤ 2 * r ^ 2 →
      |scalar s w u j| ≤ 1000 * lam ^ 2 * (r : ℝ) ^ 3 * (4 * R / (lam * r)) ^ j) :
    |Real.exp (raw s w u 2 / 2) * (∑ x ∈ s, w x * Real.cos (u x)) -
        Real.cos (raw s w u 3 / 6)| ≤ 1024001 / R := by
  obtain ⟨ha, h2, hM, h4⟩ := parameter_bounds hR hr hl
  have hR0 : 0 < R := by linarith
  have hsmall : 512000 / R ≤ 1 := (div_le_iff₀ hR0).mpr (by linarith)
  have hn : 3 ≤ 2 * r ^ 2 := by nlinarith
  have h := cosine_estimate hw hw1 hc hn (even_two_mul _) (by positivity) ha h2 hp hM
    (h4.trans hsmall)
  refine h.trans ?_
  apply le_trans (add_le_add (exponential_tail hR hr) (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2)))
  exact le_of_eq (by ring)

section Projections

variable {ι : Type*}

def proj (A : Finset ι) (X : Ω → ι → ℝ) (t : ι → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ A, t i * X x i

theorem proj_centered (A : Finset ι) {s : Finset Ω} {w : Ω → ℝ} {X : Ω → ι → ℝ}
    (t : ι → ℝ) (hc : ∀ i ∈ A, ∑ x ∈ s, w x * X x i = 0) :
    raw s w (proj A X t) 1 = 0 := by
  simp only [raw, proj, pow_one, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  simp_rw [mul_left_comm (w _) (t i)]
  rw [← mul_sum, hc i hi, mul_zero]

def cov (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ι → ℝ) (i j : ι) : ℝ :=
  ∑ x ∈ s, w x * X x i * X x j

def third (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ι → ℝ) (k : ι × ι × ι) : ℝ :=
  (∑ x ∈ s, w x * X x k.1 * X x k.2.1 * X x k.2.2) / 6

theorem proj_square (A : Finset ι) (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ι → ℝ)
    (t : ι → ℝ) :
    raw s w (proj A X t) 2 = ∑ i ∈ A, ∑ j ∈ A, cov s w X i j * t i * t j := by
  simp only [raw, proj, cov, sq, mul_sum, sum_mul]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

theorem proj_cube (A : Finset ι) (s : Finset Ω) (w : Ω → ℝ) (X : Ω → ι → ℝ)
    (t : ι → ℝ) :
    raw s w (proj A X t) 3 / 6 =
      ∑ j ∈ A ×ˢ (A ×ˢ A), third s w X j * (t j.1 * t j.2.1 * t j.2.2) := by
  simp only [raw, proj, third, sum_div, sum_mul]
  rw [sum_comm (s := A ×ˢ (A ×ˢ A))]
  refine sum_congr rfl fun x _ => ?_
  rw [show 3 = 1 + 2 by decide, pow_add, pow_one, sq]
  simp only [sum_product, sum_mul, mul_sum, sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

/-- The estimate in coordinates. The projection can be supported on any
subset A. All repeated indices are included in the phase. -/
theorem projected_cube_rate (A : Finset ι) {s : Finset Ω} {w : Ω → ℝ}
    {X : Ω → ι → ℝ} (t : ι → ℝ) {r : ℕ} {R lam : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (hc : ∀ i ∈ A, ∑ x ∈ s, w x * X x i = 0)
    (hr2 : 2 ≤ r) (hR : 1000000 ≤ R) (hr : R ^ 5 = (r : ℝ)) (hl : 1 ≤ lam)
    (hp : ∀ j, 2 ≤ j → j ≤ 2 * r ^ 2 →
      |scalar s w (proj A X t) j| ≤ 1000 * lam ^ 2 * (r : ℝ) ^ 3 *
        (4 * R / (lam * r)) ^ j) :
    |Real.exp ((∑ i ∈ A, ∑ j ∈ A, cov s w X i j * t i * t j) / 2) *
      (∑ x ∈ s, w x * Real.cos (proj A X t x)) -
      Real.cos (∑ j ∈ A ×ˢ (A ×ˢ A), third s w X j * (t j.1 * t j.2.1 * t j.2.2))|
        ≤ 1024001 / R := by
  rw [← proj_square, ← proj_cube]
  exact cube_rate hw hw1 (proj_centered A t hc) hr2 hR hr hl hp

end Projections

end MR.Characteristic
end
end

/-! # Frequency -/
section
/-!
# A concrete Fourier test with compact support and nonnegative spectrum

We take the squared modulus of the Fourier transform of a smooth real bump as
a frequency density, and normalise by its integral. Mathlib uses the Fourier
character exp(2πix). The support of the initial bump is chosen small enough to
absorb the resulting factor 2π in the ordinary cosine transform.
-/

open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap ENNReal ComplexConjugate
noncomputable section
namespace MR.Frequency

def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 128, 1 / 64, by norm_num, by norm_num⟩

lemma bump_one : bump 0 = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

lemma bump_zero {t : ℝ} (ht : 1 / 64 ≤ |t|) : bump t = 0 := by
  apply bump.zero_of_le_dist
  rwa [dist_zero_right, Real.norm_eq_abs]

lemma compact (d : ℝ) : HasCompactSupport (fun v => (bump (v + d) : ℂ)) := by
  exact (bump.hasCompactSupport.comp_homeomorph (Homeomorph.addRight d)).comp_left
    (g := Complex.ofReal) Complex.ofReal_zero

lemma smooth (d : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun v => (bump (v + d) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp (contDiff_id.add contDiff_const))

def shifted (d : ℝ) : 𝓢(ℝ, ℂ) := (compact d).toSchwartzMap (smooth d)

lemma shifted_apply (d v : ℝ) : shifted d v = (bump (v + d) : ℂ) := rfl

lemma shifted_zero (v : ℝ) : shifted 0 v = (bump v : ℂ) := by simp [shifted_apply]

def wave : 𝓢(ℝ, ℂ) := 𝓕 (shifted 0)

lemma wave_even (u : ℝ) : wave (-u) = wave u := by
  unfold wave
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  rw [← integral_neg_eq_self (fun v : ℝ => 𝐞 (-(v * -u)) • shifted 0 v) volume]
  simp only [neg_mul_neg, shifted_zero, bump.neg]

lemma shift_identity (d u : ℝ) :
    𝓕 (shifted d) u = Complex.exp (↑(2 * π * d * u) * Complex.I) * wave u := by
  unfold wave
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq,
    Real.fourier_real_eq]
  rw [← integral_add_right_eq_self (fun v : ℝ => 𝐞 (-(v * u)) • shifted 0 v) d,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun v => ?_
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, shifted_apply, add_zero]
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

def spectral (u : ℝ) : ℝ := ‖wave u‖ ^ 2

lemma spectral_nonneg (u : ℝ) : 0 ≤ spectral u := sq_nonneg _

lemma spectral_continuous : Continuous spectral := wave.continuous.norm.pow 2

lemma spectral_moment (k : ℕ) : Integrable (fun u => |u| ^ k * spectral u) volume := by
  let G := SchwartzMap.smulLeftCLM ℂ wave wave
  have h : ∀ u, ‖G u‖ = spectral u := by
    intro u
    unfold G spectral
    rw [SchwartzMap.smulLeftCLM_apply wave.hasTemperateGrowth, norm_smul, sq]
  simpa only [h, Real.norm_eq_abs] using G.integrable_pow_mul (volume : Measure ℝ) k

lemma spectral_int : Integrable spectral volume := by simpa using spectral_moment 0

/-- Plancherel applied to two copies of the bump separated by d. -/
theorem correlation_complex (d : ℝ) :
    (∫ u, Complex.exp (↑(2 * π * d * u) * Complex.I) * (spectral u : ℂ)) =
      ∫ v, (↑(bump (v + d) * bump v) : ℂ) := by
  calc
    _ = ∫ u, inner ℂ (𝓕 (shifted 0) u) (𝓕 (shifted d) u) := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun u => ?_
      dsimp only
      rw [RCLike.inner_apply, shift_identity d u]
      change _ = _ * wave u * conj (wave u)
      rw [mul_assoc _ (wave u) (conj (wave u)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    _ = ∫ v, inner ℂ (shifted 0 v) (shifted d v) :=
      SchwartzMap.integral_inner_fourier_fourier _ _
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      simp only [RCLike.inner_apply, shifted_apply, add_zero,
        Complex.conj_ofReal, Complex.ofReal_mul]

/-- The unnormalised cosine transform is a nonnegative autocorrelation. -/
theorem correlation (x : ℝ) :
    (∫ u, spectral u * Real.cos (u * x)) = ∫ v, bump (v + x / (2 * π)) * bump v := by
  let d := x / (2 * π)
  have hi : Integrable (fun u => Complex.exp (↑(2 * π * d * u) * Complex.I) *
      (spectral u : ℂ)) volume := by
    apply spectral_int.mono'
    · have h := spectral_continuous
      fun_prop
    · exact Filter.Eventually.of_forall fun u => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_of_nonneg (spectral_nonneg u)]
  have h := Complex.reCLM.integral_comp_comm hi
  rw [correlation_complex, integral_complex_ofReal, Complex.reCLM_apply, Complex.ofReal_re] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  have hπ : 2 * π * d * u = u * x := by
    unfold d
    field_simp
  simp only [hπ, Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]

lemma correlation_zero {x : ℝ} (hx : 1 / 2 ≤ |x|) (v : ℝ) :
    bump (v + x / (2 * π)) * bump v = 0 := by
  by_cases hv : 1 / 64 ≤ |v|
  · rw [bump_zero hv, mul_zero]
  have hd : 1 / 16 ≤ |x / (2 * π)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π), le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hh := abs_sub_le (v + x / (2 * π)) 0 v
  rw [sub_zero, zero_sub, abs_neg, add_sub_cancel_left] at hh
  rw [bump_zero (show 1 / 64 ≤ |v + x / (2 * π)| by linarith), zero_mul]

def mass : ℝ := ∫ u, spectral u

theorem mass_pos : 0 < mass := by
  have h : mass = ∫ v : ℝ, bump v * bump v := by simpa [mass] using correlation 0
  rw [h]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : ℝ))
    (bump.continuous.mul bump.continuous)
    (bump.hasCompactSupport.mul_right) (fun _ => mul_nonneg bump.nonneg bump.nonneg)
    (by simp [bump_one])

/-- Squared modulus of the Fourier transform, as a probability density. -/
def density (u : ℝ) : ℝ := spectral u / mass
def law : Measure ℝ := volume.withDensity (fun u => ENNReal.ofReal (density u))

lemma density_nonneg (u : ℝ) : 0 ≤ density u :=
  div_nonneg (spectral_nonneg u) mass_pos.le

lemma density_meas : Measurable (fun u => ENNReal.ofReal (density u)) :=
  (spectral_continuous.div_const mass).measurable.ennreal_ofReal

lemma density_even (u : ℝ) : density (-u) = density u :=
  by simp only [density, spectral, wave_even]

instance probability : IsProbabilityMeasure law := by
  constructor
  have hi : Integrable density volume := spectral_int.div_const mass
  have hn : 0 ≤ᵐ[volume] density := Filter.Eventually.of_forall density_nonneg
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  unfold density
  rw [integral_div]
  change ENNReal.ofReal (mass / mass) = 1
  rw [div_self mass_pos.ne', ENNReal.ofReal_one]

instance symmetry : law.IsNegInvariant := by
  constructor
  change Measure.map Neg.neg law = law
  ext S hS
  rw [Measure.map_apply measurable_neg hS]
  unfold law
  rw [withDensity_apply _ (measurable_neg hS), withDensity_apply _ hS,
    ← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS]
  rw [← lintegral_neg_eq_self (S.indicator fun u => ENNReal.ofReal (density u))]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  by_cases h : -u ∈ S <;> simp [Set.indicator, density_even, h]

/-- All positive integral moments of the law are finite. -/
theorem moments (k : ℕ) : Integrable (fun u => |u| ^ k) law := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul' density_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun u : ℝ => (ENNReal.ofReal (density u)).toReal • |u| ^ k) =
      fun u => (|u| ^ k * spectral u) / mass := by
    funext u
    rw [ENNReal.toReal_ofReal (density_nonneg u), smul_eq_mul, density]
    ring
  rw [he]
  exact (spectral_moment k).div_const mass

theorem cosine_identity (x : ℝ) :
    (∫ u, Real.cos (u * x) ∂law) = (∫ v, bump (v + x / (2 * π)) * bump v) / mass := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul density_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← correlation,
    ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (density_nonneg u), smul_eq_mul, density]
  ring

theorem nonnegative (x : ℝ) : 0 ≤ ∫ u, Real.cos (u * x) ∂law := by
  rw [cosine_identity]
  exact div_nonneg (integral_nonneg fun _ => mul_nonneg bump.nonneg bump.nonneg) mass_pos.le

theorem outside {x : ℝ} (hx : 1 / 2 ≤ |x|) : (∫ u, Real.cos (u * x) ∂law) = 0 := by
  rw [cosine_identity]
  simp [correlation_zero hx]

theorem support (x : ℝ) (hx : (∫ u, Real.cos (u * x) ∂law) ≠ 0) : |x| ≤ 1 / 2 :=
  (lt_of_not_ge fun h => hx (outside h)).le

/-- The absolute constants for coordinate deletion and phase control. -/
def b : ℝ := ∫ u, Real.exp (-16000 * u ^ 2) ∂law
def m (k : ℕ) : ℝ := ∫ u, |u| ^ k ∂law

lemma b_pos : 0 < b := by
  have hi : Integrable (fun u => Real.exp (-16000 * u ^ 2)) law := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hs : Function.support (fun u : ℝ => Real.exp (-16000 * u ^ 2)) = Set.univ := by
    ext u
    simp [Function.mem_support, Real.exp_ne_zero]
  unfold b
  rw [integral_pos_iff_support_of_nonneg (fun u => (Real.exp_pos _).le) hi, hs,
    measure_univ]
  exact zero_lt_one

lemma m_nonneg (k : ℕ) : 0 ≤ m k := integral_nonneg fun _ => by positivity

def lambdaMin : ℝ := max 1 (max (256000 * m 3 / b) (Real.log (4 / b)))

lemma lambda_bounds {lam : ℝ} (hl : lambdaMin ≤ lam) :
    1 ≤ lam ∧ 256000 * m 3 / b ≤ lam ∧ Real.log (4 / b) ≤ lam := by
  simpa only [lambdaMin, max_le_iff] using hl

def band (R : ℝ) : Set ℝ := {u | |u| ≤ R}
def tail (R : ℝ) : ℝ := law.real (band R)ᶜ

lemma band_meas (R : ℝ) : MeasurableSet (band R) :=
  measurableSet_le measurable_id.abs measurable_const

lemma band_even (R : ℝ) : Neg.neg ⁻¹' band R = band R := by
  ext u
  simp [band]

lemma tail_nonneg (R : ℝ) : 0 ≤ tail R := measureReal_nonneg

theorem tail_decay {R : ℝ} (hR : 0 < R) (k : ℕ) : tail R ≤ m k / R ^ k := by
  have hs : (band R)ᶜ ⊆ {u : ℝ | R ^ k ≤ |u| ^ k} := by
    intro u hu
    have h : ¬ |u| ≤ R := hu
    exact pow_le_pow_left₀ hR.le (le_of_not_ge h) k
  rw [le_div_iff₀ (by positivity), mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity))
  exact mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ =>
    by positivity) (moments k) (R ^ k)

lemma tail_scale {r : ℕ} {R : ℝ} (hR : 0 < R) (hr : R ^ 5 = (r : ℝ)) :
    (r : ℝ) * (tail R / b) ≤ m 10 / b / r := by
  have hb := b_pos
  rw [← hr]
  have ht := tail_decay hR 10
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hb.le)
    (by positivity : 0 ≤ R ^ 5))
  exact le_of_eq (by field_simp)

theorem gamma_bound {r : ℕ} {R : ℝ} (hR : 0 < R) (hr : R ^ 5 = (r : ℝ))
    (hbig : 64 * (m 10 / b) ≤ (r : ℝ)) :
    (1 + tail R / b) ^ r - 1 ≤ 1 / 63 := by
  have hr0 : (0 : ℝ) < r := by rw [← hr]; positivity
  have ht : (r : ℝ) * (tail R / b) ≤ 1 / 64 := by
    apply (tail_scale hR hr).trans
    rw [div_le_iff₀ hr0]
    linarith
  have he : 1 + tail R / b ≤ Real.exp (tail R / b) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hpos := div_nonneg (tail_nonneg R) b_pos.le
  have h := pow_le_pow_left₀ (by positivity) he r
  rw [← Real.exp_natCast_mul] at h
  have hc := (h.trans (Real.exp_le_exp.mpr ht)).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  linarith

/-- The comparison budget for the explicit characteristic error in
MR.Characteristic.cube_rate. -/
theorem small_error {r : ℕ} {R : ℝ} (hR : 10000000 ≤ R) (hr : R ^ 5 = (r : ℝ))
    (hbig : 64 * (m 10 / b) ≤ (r : ℝ)) :
    1024001 / R + 3 * ((1 + tail R / b) ^ r - 1) ≤ 1 / 4 := by
  have h0 : 0 < R := by linarith
  have he : 1024001 / R ≤ 1 / 8 := (div_le_iff₀ h0).mpr (by linarith)
  linarith [gamma_bound h0 hr hbig]

def radius (r : ℕ) := (r : ℝ) ^ (1 / 5 : ℝ)

lemma radius_pow (r : ℕ) : (radius r) ^ 5 = (r : ℝ) := by
  simpa [radius, one_div] using Real.rpow_inv_natCast_pow
    (Nat.cast_nonneg (α := ℝ) r) (by decide : 5 ≠ 0)

/-- The test and its constants are independent of the dimension. -/
theorem large_dimensions :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r ≥ r₀, 10000000 ≤ radius r ∧
      1024001 / radius r + 3 * ((1 + tail (radius r) / b) ^ r - 1) ≤ 1 / 4 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max ((10000000 : ℝ) ^ 5) (64 * (m 10 / b)))
  refine ⟨max n 2, le_max_right _ _, ?_⟩
  intro r hr
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast (le_max_left _ _).trans hr
  obtain ⟨hr1, hr2⟩ := max_le_iff.mp (hn.trans hnr)
  have hR : 10000000 ≤ radius r := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by unfold radius; positivity)
    rwa [radius_pow]
  exact ⟨hR, small_error hR (radius_pow r) hr2⟩

end MR.Frequency
end
end

/-! # Fourier -/
section
/-!
# Fourier comparison for simultaneous selection

The functions on the finite sample space are real. The Fourier test and its tail
are real by symmetry, and only the real part of the characteristic function is
needed. The lemmas for continuous frequencies use Bochner integrals.
-/

open Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace MR.Fourier

variable {ι Ω : Type*} [DecidableEq ι]

/-- An elementary product estimate in the ordered ring of reals. -/
lemma prod_bound (A : Finset ι) (g : ι → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hg : ∀ i ∈ A, |g i| ≤ p) : |∏ i ∈ A, g i| ≤ p ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j A hj ih =>
    rw [prod_insert hj, abs_mul, card_insert_of_notMem hj, pow_succ']
    exact mul_le_mul (hg j (by simp)) (ih (fun i hi => hg i (by simp [hi])))
      (abs_nonneg _) hp

/-- The nonempty subsets in the product expansion are exactly the error terms. -/
theorem truncation_pointwise (A : Finset ι) (f h : ι → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hf : ∀ i, 0 ≤ f i) (hh : ∀ i, |h i| ≤ p) :
    |(∏ i ∈ A, f i) - ∏ i ∈ A, (f i - h i)| ≤
      ∑ J ∈ A.powerset.erase ∅, p ^ J.card * ∏ i ∈ A \ J, f i := by
  let T := fun J : Finset ι => (∏ i ∈ J, -h i) * ∏ i ∈ A \ J, f i
  have hT : (∏ i ∈ A, (f i - h i)) - ∏ i ∈ A, f i =
      ∑ J ∈ A.powerset.erase ∅, T J := by
    rw [sum_erase_eq_sub (show (∅ : Finset ι) ∈ A.powerset by simp)]
    have hs := prod_add (fun i => -h i) f A
    have he : ∀ i, f i - h i = -h i + f i := fun i => by ring
    simp_rw [he]
    rw [hs]
    simp [T]
  rw [abs_sub_comm, hT]
  refine (abs_sum_le_sum_abs T _).trans (sum_le_sum fun J _ => ?_)
  have hpos : 0 ≤ ∏ i ∈ A \ J, f i := prod_nonneg fun i _ => hf i
  unfold T
  rw [abs_mul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (prod_bound J (fun i => -h i) hp
    (fun i _ => by simpa only [abs_neg] using hh i)) hpos

/-- A conditional expectation of the product test on a finite space. -/
def test (s : Finset Ω) (q : Ω → ℝ) (f : Ω → ι → ℝ) (A : Finset ι) : ℝ :=
  ∑ x ∈ s, q x * ∏ i ∈ A, f x i

theorem truncation (A : Finset ι) (s : Finset Ω) (q : Ω → ℝ) (f h : Ω → ι → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hf : ∀ x ∈ s, ∀ i, 0 ≤ f x i) (hh : ∀ x ∈ s, ∀ i, |h x i| ≤ p) :
    |test s q f A - test s q (fun x i => f x i - h x i) A| ≤
      ∑ J ∈ A.powerset.erase ∅, p ^ J.card * test s q f (A \ J) := by
  unfold test
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [Finset.mul_sum (s := s)]
  rw [sum_comm (s := A.powerset.erase ∅)]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hq x hx)]
  refine (mul_le_mul_of_nonneg_left (truncation_pointwise A (f x) (h x) hp
    (hf x hx) (hh x hx)) (hq x hx)).trans ?_
  rw [Finset.mul_sum]
  exact le_of_eq (sum_congr rfl fun J _ => by ring)

/-- Iterate one-coordinate deletion without losing factors on the surviving set. -/
lemma delete_many (U A J : Finset ι) (D : Finset ι → ℝ) {b : ℝ}
    (hb : 0 < b) (hd : ∀ I ⊆ U, ∀ i ∈ I, b * D (I.erase i) ≤ D I)
    (hA : A ⊆ U) (hJ : J ⊆ A) : b ^ J.card * D (A \ J) ≤ D A := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have hsub : J ⊆ A := (subset_insert j J).trans hJ
    have hjA : j ∈ A := hJ (mem_insert_self j J)
    have hj' : j ∈ A \ J := mem_sdiff.mpr ⟨hjA, hj⟩
    rw [card_insert_of_notMem hj, pow_succ, sdiff_insert, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hd _ (sdiff_subset.trans hA) j hj')
      (pow_nonneg hb.le _)).trans (ih hsub)

lemma subset_weights (A : Finset ι) (a : ℝ) :
    ∑ J ∈ A.powerset.erase ∅, a ^ J.card = (1 + a) ^ A.card - 1 := by
  rw [sum_erase_eq_sub (show (∅ : Finset ι) ∈ A.powerset by simp)]
  have h := prod_one_add (f := fun _ : ι => a) A
  simp only [prod_const] at h
  simp [h]

/-- Section 3 compares the integrals on all coordinate subsets at once.
Strong induction on the size of the subset bounds the truncation error
relative to its Gaussian mass, starting with the empty set. -/
theorem relative_error (U : Finset ι) (D F G : Finset ι → ℝ) {b p ε γ : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hD : D ∅ = 1)
    (hd : ∀ A ⊆ U, ∀ i ∈ A, b * D (A.erase i) ≤ D A)
    (hw : (1 + p / b) ^ U.card - 1 ≤ γ)
    (hsmall : ε + 2 * γ ≤ 1)
    (ht : ∀ A ⊆ U, |F A - G A| ≤
      ∑ J ∈ A.powerset.erase ∅, p ^ J.card * F (A \ J))
    (hg : ∀ A ⊆ U, G A ≤ (1 + ε) * D A) :
    ∀ A ⊆ U, b ^ A.card ≤ D A ∧ |F A - G A| ≤ 2 * γ * D A ∧ F A ≤ 2 * D A := by
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hA
    have hlow : b ^ A.card ≤ D A := by
      simpa [hD] using delete_many U A A D hb hd hA (Subset.refl _)
    have hpos : 0 ≤ D A := (pow_nonneg hb.le _).trans hlow
    have hwA : (1 + p / b) ^ A.card - 1 ≤ γ := by
      apply le_trans _ hw
      exact sub_le_sub (pow_le_pow_right₀
        (le_add_of_nonneg_right (div_nonneg hp hb.le)) (card_le_card hA)) le_rfl
    have herr : |F A - G A| ≤ 2 * γ * D A := by
      calc
        |F A - G A| ≤ _ := ht A hA
        _ ≤ ∑ J ∈ A.powerset.erase ∅, (p / b) ^ J.card * (2 * D A) := by
          refine sum_le_sum fun J hJ => ?_
          obtain ⟨hne, hj⟩ := mem_erase.mp hJ
          have hsub := mem_powerset.mp hj
          have hproper := sdiff_ssubset hsub (Finset.ne_empty_iff_nonempty.mp hne)
          have hF := (ih (A \ J) hproper (sdiff_subset.trans hA)).2.2
          have heq : p ^ J.card = (p / b) ^ J.card * b ^ J.card := by
            rw [← mul_pow, div_mul_cancel₀ _ hb.ne']
          calc
            p ^ J.card * F (A \ J) ≤ p ^ J.card * (2 * D (A \ J)) :=
              mul_le_mul_of_nonneg_left hF (pow_nonneg hp _)
            _ = (p / b) ^ J.card * (2 * (b ^ J.card * D (A \ J))) := by
              rw [heq]; ring
            _ ≤ (p / b) ^ J.card * (2 * D A) := by
              have hdJ := delete_many U A J D hb hd hA hsub
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ((1 + p / b) ^ A.card - 1) * (2 * D A) := by
          rw [← sum_mul, subset_weights]
        _ ≤ γ * (2 * D A) := mul_le_mul_of_nonneg_right hwA (by positivity)
        _ = 2 * γ * D A := by ring
    refine ⟨hlow, herr, ?_⟩
    linarith [le_abs_self (F A - G A), hg A hA,
      mul_le_mul_of_nonneg_right hsmall hpos]

/-- Real part of the retained cubic phase minus the relative errors. -/
theorem comparison (U : Finset ι) (D F G : Finset ι → ℝ) {b p ε γ : ℝ}
    (hb : 0 < b) (hp : 0 ≤ p) (hD : D ∅ = 1)
    (hd : ∀ A ⊆ U, ∀ i ∈ A, b * D (A.erase i) ≤ D A)
    (hw : (1 + p / b) ^ U.card - 1 ≤ γ)
    (hsmall : ε + 3 * γ ≤ 1 / 4)
    (ht : ∀ A ⊆ U, |F A - G A| ≤
      ∑ J ∈ A.powerset.erase ∅, p ^ J.card * F (A \ J))
    (hg : ∀ A ⊆ U, G A ≤ (1 + ε) * D A)
    (hfull : (3 / 4 - ε - γ) * D U ≤ G U) :
    b ^ U.card / 2 ≤ F U := by
  have hw0 : 0 ≤ γ := by
    have h := one_add_mul_le_pow (a := p / b)
      (by linarith [div_nonneg hp hb.le]) U.card
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) (div_nonneg hp hb.le)]
  obtain ⟨hlow, herr, _⟩ := relative_error U D F G hb hp hD hd hw (by linarith)
    ht hg U (Subset.refl _)
  have hpos : 0 ≤ D U := (pow_nonneg hb.le _).trans hlow
  linarith [neg_le_abs (F U - G U), mul_le_mul_of_nonneg_right hsmall hpos]

/-- The event measured by the proposition is strict. -/
def success (U : Finset ι) (s : Finset Ω) (q : Ω → ℝ) (Z : Ω → ι → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ s, if ∀ i ∈ U, -1 < Z x i then q x else 0

theorem test_le_success (U : Finset ι) (s : Finset Ω) (q : Ω → ℝ) (Z : Ω → ι → ℝ)
    (m : ι → ℝ) (f : ℝ → ℝ) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hm : ∀ i ∈ U, -(1 / 100000) ≤ m i)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hs : ∀ u, f u ≠ 0 → |u| ≤ 1 / 2) :
    test s q (fun x i => f (Z x i - m i)) U ≤ success U s q Z := by
  classical
  unfold success test
  refine sum_le_sum fun x hx => ?_
  split_ifs with h
  · have ht := prod_bound U (fun i => f (Z x i - m i)) zero_le_one
      (fun i _ => by rw [abs_of_nonneg (hf _).1]; exact (hf _).2)
    rw [one_pow] at ht
    exact mul_le_of_le_one_right (hq x hx) ((le_abs_self _).trans ht)
  · push Not at h
    obtain ⟨i, hi, hbad⟩ := h
    have hz : f (Z x i - m i) = 0 := by
      by_contra hne
      have hu := (abs_le.mp (hs _ hne)).1
      linarith [hm i hi]
    rw [prod_eq_zero hi hz, mul_zero]

/-- Conditional lower bound for one pair of cells. The two Fourier estimates
are stated at the level of the truncated integrals represented by real products. -/
theorem conditional_selection (U : Finset ι) (s : Finset Ω) (q : Ω → ℝ)
    (Z : Ω → ι → ℝ) (m : ι → ℝ) (f h : ℝ → ℝ) (D : Finset ι → ℝ)
    {b p ε γ : ℝ} (hb : 0 < b) (hp : 0 ≤ p)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∀ i ∈ U, -(1 / 100000) ≤ m i)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (hs : ∀ u, f u ≠ 0 → |u| ≤ 1 / 2)
    (hh : ∀ u, |h u| ≤ p)
    (hD : D ∅ = 1) (hd : ∀ A ⊆ U, ∀ i ∈ A, b * D (A.erase i) ≤ D A)
    (hw : (1 + p / b) ^ U.card - 1 ≤ γ) (hsmall : ε + 3 * γ ≤ 1 / 4)
    (hg : ∀ A ⊆ U, test s q (fun x i => f (Z x i - m i) - h (Z x i - m i)) A
      ≤ (1 + ε) * D A)
    (hfull : (3 / 4 - ε - γ) * D U ≤
      test s q (fun x i => f (Z x i - m i) - h (Z x i - m i)) U) :
    b ^ U.card / 2 ≤ success U s q Z := by
  apply le_trans _ (test_le_success U s q Z m f hq hm hf hs)
  apply comparison U D _ _ hb hp hD hd hw hsmall _ hg hfull
  intro A _
  exact truncation A s q (fun x i => f (Z x i - m i)) (fun x i => h (Z x i - m i))
    hp hq (fun _ _ _ => (hf _).1) (fun _ _ _ => hh _)

theorem exp_le_quarter_pow {r : ℕ} (hr : 1 ≤ r) {b L : ℝ} (hb : 0 < b)
    (hL : Real.log (4 / b) ≤ L) : Real.exp (-L * r) ≤ b ^ r / 4 := by
  have h1 : Real.exp (-L) ≤ b / 4 := by
    have h2 : 4 / b ≤ Real.exp L := (Real.log_le_iff_le_exp (by positivity)).mp hL
    rw [Real.exp_neg]
    simpa using one_div_le_one_div_of_le (by positivity : 0 < 4 / b) h2
  rw [mul_comm, Real.exp_natCast_mul]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h1 r).trans ?_
  rw [div_pow]
  have h4 : (4 : ℝ) ≤ 4 ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hr
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h4

/-- Average over the pairs of cells, retaining only a subfamily of mass ≥ 1/2. -/
theorem average_cells {C : Type*} (all good : Finset C) (w a : C → ℝ)
    (hsub : good ⊆ all) (hw : ∀ c ∈ all, 0 ≤ w c) (ha : ∀ c ∈ all, 0 ≤ a c)
    (hm : 1 / 2 ≤ ∑ c ∈ good, w c) {r : ℕ} (hr : 1 ≤ r) {b L : ℝ}
    (hb : 0 < b) (hL : Real.log (4 / b) ≤ L)
    (hgood : ∀ c ∈ good, b ^ r / 2 ≤ a c) :
    Real.exp (-L * r) ≤ ∑ c ∈ all, w c * a c := by
  calc
    _ ≤ b ^ r / 4 := exp_le_quarter_pow hr hb hL
    _ = 1 / 2 * (b ^ r / 2) := by ring
    _ ≤ (∑ c ∈ good, w c) * (b ^ r / 2) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ∑ c ∈ good, w c * a c := by
      rw [sum_mul]
      exact sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hgood c hc) (hw c (hsub hc))
    _ ≤ ∑ c ∈ all, w c * a c :=
      sum_le_sum_of_subset_of_nonneg hsub fun c hc _ => mul_nonneg (hw c hc) (ha c hc)

section Gaussian

/-- The Gaussian factor when the deleted frequency equals u. Here Q is the
quadratic form in the remaining frequencies and c is its cross coefficient. -/
def gauss (Q c v u : ℝ) : ℝ := Real.exp (-(Q + 2 * c * u + v * u ^ 2) / 2)

lemma paired_frequencies {v : ℝ} (hv : v ≤ 32000) (Q c u : ℝ) :
    Real.exp (-16000 * u ^ 2) * Real.exp (-Q / 2) ≤
      (gauss Q c v u + gauss Q c v (-u)) / 2 := by
  have he : (gauss Q c v u + gauss Q c v (-u)) / 2 =
      Real.exp (-v * u ^ 2 / 2) * Real.exp (-Q / 2) * Real.cosh (c * u) := by
    unfold gauss
    rw [Real.cosh_eq, ← Real.exp_add, mul_div_assoc', mul_add,
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [he]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_cosh _))
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg u)]

lemma gauss_unit {Q c v u : ℝ} (h : 0 ≤ Q + 2 * c * u + v * u ^ 2) :
    ‖gauss Q c v u‖ ≤ 1 := by
  unfold gauss
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith

theorem gaussian_slice (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant]
    {v : ℝ} (hv : v ≤ 32000) (Q c : ℝ) (hpos : ∀ u : ℝ, 0 ≤ Q + 2 * c * u + v * u ^ 2) :
    (∫ u, Real.exp (-16000 * u ^ 2) ∂μ) * Real.exp (-Q / 2) ≤
      ∫ u, gauss Q c v u ∂μ := by
  have h : Integrable (gauss Q c v) μ := by
    exact Integrable.of_bound (by unfold gauss; fun_prop) 1
      (Filter.Eventually.of_forall fun u => gauss_unit (hpos u))
  have he : (∫ u, (gauss Q c v u + gauss Q c v (-u)) / 2 ∂μ) =
      ∫ u, gauss Q c v u ∂μ := by
    rw [integral_div, integral_add h h.comp_neg, integral_neg_eq_self]
    ring
  rw [← integral_mul_const, ← he]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun u =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    ((h.add h.comp_neg).div_const 2) (Filter.Eventually.of_forall (paired_frequencies hv Q c))

/-- Integrated coordinate deletion. Splitting off one factor of the product
measure is enough. No external nondegeneracy assumption is used. -/
theorem gaussian_delete {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] {v : ℝ} (hv : v ≤ 32000)
    (Q c : T → ℝ) (hq : Measurable Q) (hc : Measurable c)
    (hpos : ∀ t u, 0 ≤ Q t + 2 * c t * u + v * u ^ 2) :
    (∫ u, Real.exp (-16000 * u ^ 2) ∂μ) * (∫ t, Real.exp (-Q t / 2) ∂ν) ≤
      ∫ z, gauss (Q z.1) (c z.1) v z.2 ∂(ν.prod μ) := by
  have h : Integrable (fun z : T × ℝ => gauss (Q z.1) (c z.1) v z.2) (ν.prod μ) := by
    exact Integrable.of_bound (by unfold gauss; fun_prop) 1
      (Filter.Eventually.of_forall fun z => gauss_unit (hpos z.1 z.2))
  rw [integral_prod _ h, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    mul_nonneg (integral_nonneg fun u => (Real.exp_pos _).le) (Real.exp_pos _).le)
    h.integral_prod_left (Filter.Eventually.of_forall fun t =>
      gaussian_slice μ hv (Q t) (c t) (hpos t))

/-- Marginal estimate after the Gaussian cosine representation in the other
coordinates. The integrable nonnegative factor is the surviving product test. -/
theorem marginal_density {T : Type*} [MeasurableSpace T] (ν : Measure T)
    (Y H : T → ℝ) (hY : Measurable Y) (hH : Integrable H ν) (h0 : ∀ t, 0 ≤ H t)
    (u : ℝ) {w b D : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hD : 0 < D)
    (hd : b * (∫ t, H t ∂ν) ≤ D) :
    w * (∫ t, Real.cos (u * Y t) * H t ∂ν) / D ≤ w / b := by
  have hi : Integrable (fun t => Real.cos (u * Y t) * H t) ν :=
    hH.bdd_mul (by fun_prop) (c := 1) (Filter.Eventually.of_forall fun t =>
      by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hcos : (∫ t, Real.cos (u * Y t) * H t ∂ν) ≤ ∫ t, H t ∂ν :=
    integral_mono hi hH fun t => mul_le_of_le_one_left (h0 t) (Real.cos_le_one _)
  rw [div_le_div_iff₀ hD hb, mul_assoc, mul_comm _ b]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hcos hb.le).trans hd) hw

end Gaussian

section Phase

variable {T : Type*} [MeasurableSpace T]

/-- AM-GM on the three absolute coordinates. Equal indices are allowed. -/
lemma triple_bound (x y z : ℝ) :
    |x * y * z| ≤ (|x| ^ 3 + |y| ^ 3 + |z| ^ 3) / 3 := by
  rw [abs_mul, abs_mul]
  have h := mul_nonneg (show 0 ≤ |x| + |y| + |z| by positivity)
    (show 0 ≤ (|x| - |y|) ^ 2 + (|y| - |z|) ^ 2 + (|z| - |x|) ^ 2 by positivity)
  linarith only [h]

def cubic (K : Finset (ι × ι × ι)) (a : ι × ι × ι → ℝ) (X : ι → T → ℝ)
    (t : T) : ℝ :=
  ∑ j ∈ K, a j * (X j.1 t * X j.2.1 t * X j.2.2 t)

omit [DecidableEq ι] in
/-- Bound the first absolute moment of the phase from marginal third moments.
In the application a is the ordered third cumulant tensor divided by six. -/
theorem cubic_moment (ξ : Measure T) (K : Finset (ι × ι × ι))
    (a : ι × ι × ι → ℝ) (X : ι → T → ℝ) {M : ℝ}
    (hX : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun t => |X i t| ^ 3) ξ)
    (hm : ∀ i, (∫ t, |X i t| ^ 3 ∂ξ) ≤ M) :
    Integrable (fun t => |cubic K a X t|) ξ ∧
      (∫ t, |cubic K a X t| ∂ξ) ≤ (∑ j ∈ K, |a j|) * M := by
  let B := fun (j : ι × ι × ι) (t : T) =>
    |a j| * ((|X j.1 t| ^ 3 + |X j.2.1 t| ^ 3 + |X j.2.2 t| ^ 3) / 3)
  have hiB : ∀ j ∈ K, Integrable (B j) ξ := by
    intro j _
    exact ((((hi j.1).add (hi j.2.1)).add (hi j.2.2)).div_const 3).const_mul _
  have hB := integrable_finsetSum K hiB
  have hbound : ∀ t, |cubic K a X t| ≤ ∑ j ∈ K, B j t := by
    intro t
    unfold cubic
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (triple_bound _ _ _) (abs_nonneg _)
  constructor
  · refine hB.mono' (by unfold cubic; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hbound t
  · refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hB (Filter.Eventually.of_forall hbound)).trans ?_
    rw [integral_finsetSum K hiB, sum_mul]
    refine sum_le_sum fun j _ => ?_
    unfold B
    have hh : Integrable (fun t => |X j.1 t| ^ 3 + |X j.2.1 t| ^ 3) ξ :=
      (hi j.1).add (hi j.2.1)
    rw [integral_const_mul, integral_div, integral_add hh (hi j.2.2),
      integral_add (hi _) (hi _)]
    exact mul_le_mul_of_nonneg_left (by linarith [hm j.1, hm j.2.1, hm j.2.2])
      (abs_nonneg _)

theorem phase_budget {b m L C : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (hL : 0 < L)
    (hc : C ≤ 64000 / L) (hl : 256000 * m / b ≤ L) :
    C * (m / b) ≤ 1 / 4 := by
  apply le_trans (mul_le_mul_of_nonneg_right hc (div_nonneg hm hb.le))
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [(div_le_iff₀ hb).mp hl]

/-- The real part of the phase has mean at least three quarters. -/
theorem phase_lower (ξ : Measure T) [IsProbabilityMeasure ξ] (P : T → ℝ)
    (hP : Measurable P) (hi : Integrable (fun t => |P t|) ξ)
    (hm : (∫ t, |P t| ∂ξ) ≤ 1 / 4) :
    3 / 4 ≤ ∫ t, Real.cos (P t) ∂ξ := by
  have hc : Integrable (fun t => Real.cos (P t)) ξ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t =>
      by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he : (∫ t, 1 - |P t| ∂ξ) ≤ ∫ t, Real.cos (P t) ∂ξ := by
    apply integral_mono ((integrable_const _).sub hi) hc
    intro t
    have h := Real.abs_cos_sub_cos_le 0 (P t)
    simp only [Real.cos_zero, zero_sub, abs_neg] at h
    change 1 - |P t| ≤ Real.cos (P t)
    linarith [(le_abs_self _).trans h]
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at he
  linarith

end Phase

section Cube

variable {T : Type*} [MeasurableSpace T]

omit [DecidableEq ι] in
lemma frequencies_outside (ξ : Measure T) (U : Finset ι) (E : ι → Set T)
    {b p γ : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (hw : (1 + p / b) ^ U.card - 1 ≤ γ)
    (ht : ∀ i ∈ U, ξ.real (E i) ≤ p / b) :
    ξ.real (⋃ i ∈ U, E i) ≤ γ := by
  calc
    _ ≤ ∑ i ∈ U, ξ.real (E i) := measureReal_biUnion_finset_le U E
    _ ≤ ∑ _i ∈ U, p / b := sum_le_sum ht
    _ = (U.card : ℝ) * (p / b) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ γ := by
      have h := one_add_mul_le_pow (a := p / b)
        (by linarith [div_nonneg hp hb.le]) U.card
      linarith

/-- The real part of a relative characteristic-function approximation, set to
zero outside the cube, is bounded above with no dimension loss. -/
theorem cube_upper (ξ : Measure T) [IsProbabilityMeasure ξ] (B : Set T) (P R : T → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hi : Integrable R ξ)
    (hout : ∀ t ∈ B, R t = 0)
    (hin : ∀ t ∉ B, |R t - Real.cos (P t)| ≤ ε) :
    (∫ t, R t ∂ξ) ≤ 1 + ε := by
  have hh : (∫ t, R t ∂ξ) ≤ ∫ _t, 1 + ε ∂ξ := by
    apply integral_mono hi (integrable_const _)
    intro t
    change R t ≤ 1 + ε
    by_cases h : t ∈ B
    · rw [hout t h]; linarith
    · linarith [(abs_le.mp (hin t h)).2, Real.cos_le_one (P t)]
  simpa [integral_const] using hh

/-- Including the phase and the Gaussian mass of the omitted frequencies. -/
theorem cube_lower (ξ : Measure T) [IsProbabilityMeasure ξ] (B : Set T) (P R : T → ℝ)
    {ε γ : ℝ} (he : 0 ≤ ε) (hB : MeasurableSet B) (ht : ξ.real B ≤ γ)
    (hP : Measurable P) (hp : 3 / 4 ≤ ∫ t, Real.cos (P t) ∂ξ) (hi : Integrable R ξ)
    (hout : ∀ t ∈ B, R t = 0)
    (hin : ∀ t ∉ B, |R t - Real.cos (P t)| ≤ ε) :
    3 / 4 - ε - γ ≤ ∫ t, R t ∂ξ := by
  have hc : Integrable (fun t => Real.cos (P t)) ξ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun t =>
      by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hc' : Integrable (fun t => Real.cos (P t) - ε) ξ := hc.sub (integrable_const _)
  have hb : Integrable (B.indicator (fun _ => (1 : ℝ))) ξ :=
    (integrable_const _).indicator hB
  have hh : (∫ t, Real.cos (P t) - ε - B.indicator (fun _ => (1 : ℝ)) t ∂ξ)
      ≤ ∫ t, R t ∂ξ := by
    apply integral_mono (hc'.sub hb) hi
    intro t
    change Real.cos (P t) - ε - B.indicator (fun _ => (1 : ℝ)) t ≤ R t
    by_cases h : t ∈ B
    · rw [hout t h, Set.indicator_of_mem h]
      linarith [Real.cos_le_one (P t)]
    · rw [Set.indicator_of_notMem h]
      linarith [(abs_le.mp (hin t h)).1]
  rw [integral_sub hc' hb, integral_sub hc (integrable_const ε), integral_const,
    probReal_univ, one_smul, integral_indicator_const _ hB, smul_eq_mul, mul_one] at hh
  linarith

end Cube

section Cosine

/-- The one-dimensional Fourier test, using an even frequency law. -/
def cosine (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ u, Real.cos (u * x) ∂μ

lemma cosine_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    |cosine μ x| ≤ μ.real Set.univ := by
  have hi := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun u => Real.cos (u * x)) (C := 1)
    (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa [cosine, Real.norm_eq_abs] using hi

lemma cosine_as_complex (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] (x : ℝ) :
    (∫ u : ℝ, Complex.exp (↑(u * x) * Complex.I) ∂μ) = (cosine μ x : ℂ) := by
  have hi : Integrable (fun u : ℝ => Complex.exp (↑(u * x) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u =>
      (Complex.norm_exp_ofReal_mul_I _).le)
  apply Complex.ext
  · have hh := Complex.reCLM.integral_comp_comm hi
    simpa only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, cosine] using hh.symm
  · have hz := integral_neg_eq_self (fun u : ℝ => Real.sin (u * x)) μ
    simp only [neg_mul, Real.sin_neg, integral_neg] at hz
    have hh := Complex.imCLM.integral_comp_comm hi
    simp only [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im] at hh
    rw [Complex.ofReal_im, ← hh]
    linarith

omit [DecidableEq ι] in
theorem product_cosine [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant]
    (X : ι → ℝ) :
    (∫ t, Real.cos (∑ i, t i * X i) ∂(Measure.pi fun _ : ι => μ)) =
      ∏ i, cosine μ (X i) := by
  let R := fun t : ι → ℝ => Complex.exp (↑(∑ i, t i * X i) * Complex.I)
  have hi : Integrable R (Measure.pi fun _ : ι => μ) :=
    Integrable.of_bound (by unfold R; apply Continuous.aestronglyMeasurable; fun_prop) 1 (Filter.Eventually.of_forall fun _ =>
      (Complex.norm_exp_ofReal_mul_I _).le)
  have hr : (∫ t, R t ∂(Measure.pi fun _ : ι => μ)) = (↑(∏ i, cosine μ (X i)) : ℂ) := by
    unfold R
    simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
      (fun i u => Complex.exp (↑(u * X i) * Complex.I)), Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => cosine_as_complex μ (X i)
  have hh := Complex.reCLM.integral_comp_comm hi
  rw [hr, Complex.reCLM_apply, Complex.ofReal_re] at hh
  simpa only [R, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using hh

omit [DecidableEq ι] in
/-- Fubini for the conditional finite law and all selected frequency coordinates. -/
theorem test_cosine (A : Finset ι) (s : Finset Ω) (q : Ω → ℝ) (X : Ω → ι → ℝ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] :
    test s q (fun x i => cosine μ (X x i)) A =
      ∫ t, ∑ x ∈ s, q x * Real.cos (∑ i : A, t i * X x i) ∂(Measure.pi fun _ : A => μ) := by
  have hi : ∀ x ∈ s, Integrable (fun t : A → ℝ => q x * Real.cos (∑ i, t i * X x i))
      (Measure.pi fun _ : A => μ) := by
    intro x _
    apply Integrable.const_mul
    exact Integrable.of_bound (by apply Continuous.aestronglyMeasurable; fun_prop) 1
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [integral_finsetSum s hi]
  unfold test
  refine sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, product_cosine μ (fun i : A => X x i)]
  exact congrArg (q x * ·) (prod_subtype A (p := fun i => i ∈ A) (fun _ => Iff.rfl)
    (fun i => cosine μ (X x i)))

lemma restrict_even (μ : Measure ℝ) [μ.IsNegInvariant] (W : Set ℝ)
    (hW : MeasurableSet W) (hs : Neg.neg ⁻¹' W = W) : (μ.restrict W).IsNegInvariant := by
  constructor
  change Measure.map Neg.neg (μ.restrict W) = μ.restrict W
  have h := Measure.restrict_map (μ := μ) (f := Neg.neg) measurable_neg hW
  rw [hs, Measure.map_neg_eq_self] at h
  exact h.symm

/-- Decompose the Fourier transform into the low-frequency term and its tail. -/
lemma split_cosine (μ : Measure ℝ) [IsFiniteMeasure μ] (W : Set ℝ)
    (hW : MeasurableSet W) (x : ℝ) :
    cosine μ x - cosine (μ.restrict Wᶜ) x = cosine (μ.restrict W) x := by
  have hi : Integrable (fun u => Real.cos (u * x)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  unfold cosine
  exact sub_eq_iff_eq_add.mpr (integral_add_compl hW hi).symm

lemma cosine_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (W : Set ℝ) (x : ℝ) :
    |cosine (μ.restrict Wᶜ) x| ≤ μ.real Wᶜ := by
  simpa [Measure.real] using cosine_bound (μ.restrict Wᶜ) x

end Cosine

section Joint

variable {T : Type*} [MeasurableSpace T]

/-- A product-coordinate representation of the two Gaussian normalising
integrals before and after removing one coordinate. -/
structure GaussianSplit (T : Type*) [MeasurableSpace T] (μ : Measure ℝ) (D J : ℝ) where
  ν : Measure T
  finite : IsFiniteMeasure ν
  Q : T → ℝ
  c : T → ℝ
  v : ℝ
  diag : v ≤ 32000
  mQ : Measurable Q
  mc : Measurable c
  psd : ∀ t u, 0 ≤ Q t + 2 * c t * u + v * u ^ 2
  big : D = ∫ z, gauss (Q z.1) (c z.1) v z.2 ∂(ν.prod μ)
  small : J = ∫ t, Real.exp (-Q t / 2) ∂ν

theorem GaussianSplit.delete {μ : Measure ℝ} [IsFiniteMeasure μ] [μ.IsNegInvariant]
    {D J : ℝ} (g : GaussianSplit T μ D J) :
    (∫ u, Real.exp (-16000 * u ^ 2) ∂μ) * J ≤ D := by
  have := g.finite
  rw [g.small]
  exact (gaussian_delete g.ν μ g.diag g.Q g.c g.mQ g.mc g.psd).trans_eq g.big.symm

/-- Combine the conditional law of the finite sample and the normalised
Gaussian frequency integrals. The hypotheses identify the factorisations and
the real relative characteristic function on the frequency cube. The cubic
coefficients and one-coordinate moments appear separately. -/
theorem selection_from_fourier
    (U : Finset ι) (s : Finset Ω) (q : Ω → ℝ) (Z : Ω → ι → ℝ) (m : ι → ℝ)
    (W : Set ℝ) (hW : MeasurableSet W) (hsym : Neg.neg ⁻¹' W = W) (D : Finset ι → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (ξ : Finset ι → Measure T) (hξ : ∀ A, IsProbabilityMeasure (ξ A))
    (X : ι → T → ℝ) (K : Finset (ι × ι × ι)) (a : ι × ι × ι → ℝ)
    (R P : Finset ι → T → ℝ) (E : ι → Set T)
    {b p ε γ L m₃ : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (he : 0 ≤ ε)
    (hL : 0 < L) (hm₃ : 0 ≤ m₃) (hl : 256000 * m₃ / b ≤ L)
    (hw : (1 + p / b) ^ U.card - 1 ≤ γ) (hsmall : ε + 3 * γ ≤ 1 / 4)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hm : ∀ i ∈ U, -(1 / 100000) ≤ m i)
    (hn : ∀ u, 0 ≤ cosine μ u) (hs : ∀ u, cosine μ u ≠ 0 → |u| ≤ 1 / 2)
    (hfreq : μ.real Wᶜ ≤ p)
    (hD : D ∅ = 1) (hbdef : b = ∫ u, Real.exp (-16000 * u ^ 2) ∂μ)
    (split : ∀ A ⊆ U, ∀ i ∈ A, GaussianSplit T μ (D A) (D (A.erase i)))
    (hX : ∀ i, Measurable (X i))
    (hi : ∀ i, Integrable (fun t => |X i t| ^ 3) (ξ U))
    (hmom : ∀ i, (∫ t, |X i t| ^ 3 ∂(ξ U)) ≤ m₃ / b)
    (ha : (∑ j ∈ K, |a j|) ≤ 64000 / L)
    (hP : P U = cubic K a X)
    (hE : ∀ i ∈ U, MeasurableSet (E i))
    (htail : ∀ i ∈ U, (ξ U).real (E i) ≤ p / b)
    (hint : ∀ A ⊆ U, Integrable (R A) (ξ A))
    (hout : ∀ A ⊆ U, ∀ t ∈ ⋃ i ∈ A, E i, R A t = 0)
    (hin : ∀ A ⊆ U, ∀ t ∉ ⋃ i ∈ A, E i, |R A t - Real.cos (P A t)| ≤ ε)
    (embed : ∀ A : Finset ι, (A → ℝ) → T) (Q : ∀ A : Finset ι, (A → ℝ) → ℝ)
    (hchart : ∀ A ⊆ U, ∀ g : T → ℝ, Integrable g (ξ A) →
      (∀ t ∈ ⋃ i ∈ A, E i, g t = 0) →
      (∫ t, g t ∂(ξ A)) * D A =
        ∫ v, g (embed A v) * Real.exp (-Q A v / 2) ∂(Measure.pi fun _ : A => μ.restrict W))
    (hchar : ∀ A ⊆ U, ∀ᵐ v ∂(Measure.pi fun _ : A => μ.restrict W),
      R A (embed A v) * Real.exp (-Q A v / 2) =
        ∑ x ∈ s, q x * Real.cos (∑ i : A, v i * (Z x i - m i))) :
    b ^ U.card / 2 ≤ success U s q Z := by
  have hd : ∀ A ⊆ U, ∀ i ∈ A, b * D (A.erase i) ≤ D A := by
    intro A hA i hi'
    rw [hbdef]
    exact (split A hA i hi').delete
  have hpos : ∀ A ⊆ U, 0 ≤ D A := by
    intro A hA
    have hlow : b ^ A.card ≤ D A := by
      simpa [hD] using delete_many U A A D hb hd hA (Subset.refl _)
    exact (pow_nonneg hb.le _).trans hlow
  have hf : ∀ u, 0 ≤ cosine μ u ∧ cosine μ u ≤ 1 := by
    intro u
    exact ⟨hn u, (le_abs_self _).trans (by simpa using cosine_bound μ u)⟩
  have hh : ∀ u, |cosine (μ.restrict Wᶜ) u| ≤ p :=
    fun u => (cosine_tail μ W u).trans hfreq
  have hrepr : ∀ A ⊆ U, test s q (fun x i =>
      cosine μ (Z x i - m i) - cosine (μ.restrict Wᶜ) (Z x i - m i)) A =
      (∫ t, R A t ∂(ξ A)) * D A := by
    intro A hA
    have := restrict_even μ W hW hsym
    simp_rw [split_cosine μ W hW]
    rw [test_cosine A s q (fun x i => Z x i - m i) (μ.restrict W),
      hchart A hA _ (hint A hA) (hout A hA)]
    exact (integral_congr_ae (hchar A hA)).symm
  apply conditional_selection U s q Z m (cosine μ) (cosine (μ.restrict Wᶜ)) D hb hp
    hq hm hf hs hh hD hd hw hsmall
  · intro A hA
    have := hξ A
    rw [hrepr A hA]
    exact mul_le_mul_of_nonneg_right
      (cube_upper _ _ _ _ he (hint A hA) (hout A hA) (hin A hA)) (hpos A hA)
  · have := hξ U
    have hU : U ⊆ U := Subset.refl _
    rw [hrepr U hU]
    apply mul_le_mul_of_nonneg_right _ (hpos U hU)
    have hB : MeasurableSet (⋃ i ∈ U, E i) := MeasurableSet.biUnion U.countable_toSet hE
    have ht := frequencies_outside (ξ U) U E hb hp hw htail
    have hphase : 3 / 4 ≤ ∫ t, Real.cos (P U t) ∂(ξ U) := by
      rw [hP]
      obtain ⟨hi', hm'⟩ := cubic_moment (ξ U) K a X hX hi hmom
      exact phase_lower _ _ (by unfold cubic; fun_prop) hi'
        (hm'.trans (phase_budget hb hm₃ hL ha hl))
    exact cube_lower _ _ _ _ he hB ht (by rw [hP]; unfold cubic; fun_prop) hphase
      (hint U hU) (hout U hU) (hin U hU)

end Joint

end MR.Fourier
end
end

/-! # Gaussian -/
section
/-! # Gaussian comparison on coordinate subspaces

A covariance matrix is represented by a finite real Gram family V.
This permits singular matrices. Frequencies outside the selected set are
extended by zero. The reference law on each subspace is the product of
independent copies of μ on its active coordinates.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace MR.Gaussian

variable {ι α : Type*} [DecidableEq ι]

def extend (A : Finset ι) (v : A → ℝ) (j : ι) : ℝ := if hj : j ∈ A then v ⟨j, hj⟩ else 0

@[simp] lemma extend_apply (A : Finset ι) (v : A → ℝ) (j : A) : extend A v j = v j := by
  simp [extend, j.property]

lemma measurable_extend (A : Finset ι) : Measurable (extend A) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j ∈ A
  · simp only [extend, h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp [extend, h]

def base (μ : Measure ℝ) (A : Finset ι) : Measure (ι → ℝ) :=
  Measure.map (extend A) (Measure.pi fun _ : A => μ)

instance base_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) :
    IsProbabilityMeasure (base μ A) := by
  constructor
  rw [base, Measure.map_apply (measurable_extend A) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

def join (A : Finset ι) (i : ι) (p : ((A.erase i) → ℝ) × ℝ) (j : A) : ℝ :=
  if hj : j.val = i then p.2 else p.1 ⟨j.val, mem_erase.mpr ⟨hj, j.property⟩⟩

lemma measurable_join (A : Finset ι) (i : ι) : Measurable (join A i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j.val = i
  · simp [join, h]
    exact measurable_snd
  · simp only [join, h, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst

lemma join_preserves (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) {i : ι}
    (hi : i ∈ A) :
    Measure.pi (fun _ : A => μ) =
      Measure.map (join A i) ((Measure.pi fun _ : A.erase i => μ).prod μ) := by
  apply Measure.pi_eq
  intro S hS
  let B : ι → Set ℝ := fun j => if hj : j ∈ A then S ⟨j,hj⟩ else Set.univ
  have hb : ∀ j : A, B j = S j := by intro j; simp [B, j.property]
  have hc : ∀ j : A.erase i, B j = S ⟨j.val, (mem_erase.mp j.property).2⟩ := by
    intro j
    simp [B, (mem_erase.mp j.property).2]
  have he : (join A i) ⁻¹' (Set.univ.pi S) =
      (Set.univ.pi fun j : A.erase i => B j) ×ˢ B i := by
    ext p
    rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · intro h
      constructor
      · intro j
        have h' := h ⟨j.val, (mem_erase.mp j.property).2⟩
        rw [hc]
        simpa [join, (mem_erase.mp j.property).1] using h'
      · simpa [join, B, hi] using h ⟨i,hi⟩
    · rintro ⟨h1,h2⟩ j
      by_cases h : j.val = i
      · rw [← hb]
        simp [join, h, h2]
      · have ht := h1 ⟨j.val, mem_erase.mpr ⟨h,j.property⟩⟩
        rw [← hb]
        simpa [join, h] using ht
  rw [Measure.map_apply (measurable_join A i) (MeasurableSet.univ_pi hS), he,
    Measure.prod_prod, Measure.pi_pi]
  have hp (J : Finset ι) : (∏ j : J, μ (B j)) = ∏ j ∈ J, μ (B j) :=
    (prod_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => μ (B j))).symm
  rw [hp, prod_erase_mul A (fun j => μ (B j)) hi, ← hp]
  exact prod_congr rfl fun j _ => by rw [hb]

def overwrite (i : ι) (p : (ι → ℝ) × ℝ) := Function.update p.1 i p.2

lemma measurable_overwrite (i : ι) : Measurable (overwrite i) := measurable_update'

theorem split_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι)
    {i : ι} (hi : i ∈ A) :
    base μ A = Measure.map (overwrite i) ((base μ (A.erase i)).prod μ) := by
  have hh := Measure.map_prod_map (Measure.pi fun _ : A.erase i => μ) μ
    (measurable_extend (A.erase i)) measurable_id
  rw [Measure.map_id] at hh
  unfold base
  rw [join_preserves μ A hi, hh, Measure.map_map (measurable_extend A) (measurable_join A i),
    Measure.map_map (measurable_overwrite i) ((measurable_extend _).prodMap measurable_id)]
  congr 1
  funext p j
  by_cases h : j = i
  · subst j; simp [Function.comp, extend, hi, join, overwrite]
  · by_cases hj : j ∈ A <;>
      simp [Function.comp, extend, hj, h, join, overwrite]

variable [Fintype α]

def linear (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) (x : α) : ℝ :=
  ∑ i ∈ A, t i * V x i

def Q (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) : ℝ :=
  ∑ x, linear V A t x ^ 2

def cross (V : α → ι → ℝ) (A : Finset ι) (i : ι) (t : ι → ℝ) : ℝ :=
  ∑ x, linear V (A.erase i) t x * V x i

def diag (V : α → ι → ℝ) (i : ι) : ℝ := ∑ x, V x i ^ 2

def kernel (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) : ℝ := Real.exp (-Q V A t / 2)

def D (V : α → ι → ℝ) (μ : Measure ℝ) (A : Finset ι) : ℝ :=
  ∫ t, kernel V A t ∂base μ A

omit [DecidableEq ι] in
lemma q_nonneg (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) : 0 ≤ Q V A t :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma q_meas (V : α → ι → ℝ) (A : Finset ι) : Measurable (Q V A) := by
  unfold Q linear
  fun_prop

omit [DecidableEq ι] in
lemma kernel_meas (V : α → ι → ℝ) (A : Finset ι) : Measurable (kernel V A) :=
  ((q_meas V A).neg.div_const _).exp

omit [DecidableEq ι] in
lemma kernel_pos (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) : 0 < kernel V A t :=
  Real.exp_pos _

omit [DecidableEq ι] in
lemma kernel_bound (V : α → ι → ℝ) (A : Finset ι) (t : ι → ℝ) :
    ‖kernel V A t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (kernel_pos _ _ _).le, kernel, Real.exp_le_one_iff]
  linarith [q_nonneg V A t]

omit [DecidableEq ι] in
lemma kernel_int (V : α → ι → ℝ) (A : Finset ι)
    (ν : Measure (ι → ℝ)) [IsFiniteMeasure ν] : Integrable (kernel V A) ν :=
  Integrable.of_bound (kernel_meas V A).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (kernel_bound V A))

lemma D_pos (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι) :
    0 < D V μ A := by
  have hs : Function.support (kernel V A) = Set.univ := by
    ext t; simp [Function.mem_support, (kernel_pos V A t).ne']
  rw [D, integral_pos_iff_support_of_nonneg (fun t => (kernel_pos V A t).le)
    (kernel_int V A _), hs, measure_univ]
  exact zero_lt_one

lemma D_empty (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    D V μ ∅ = 1 := by simp [D, kernel, Q, linear]

omit [Fintype α] in
lemma lin_overwrite (V : α → ι → ℝ) (A : Finset ι) {i : ι} (hi : i ∈ A)
    (t : ι → ℝ) (u : ℝ) (x : α) :
    linear V A (overwrite i (t,u)) x = linear V (A.erase i) t x + u * V x i := by
  unfold linear overwrite
  rw [← sum_erase_add A _ hi, Function.update_self]
  refine congrArg (· + u * V x i) (sum_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma q_overwrite (V : α → ι → ℝ) (A : Finset ι) {i : ι} (hi : i ∈ A)
    (t : ι → ℝ) (u : ℝ) :
    Q V A (overwrite i (t,u)) =
      Q V (A.erase i) t + 2 * cross V A i t * u + diag V i * u ^ 2 := by
  unfold Q cross diag
  simp only [lin_overwrite V A hi, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The two integrals of the one-coordinate deletion step, realised using
the same ambient frequency space for every subset. -/
def split (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) {i : ι} (hi : i ∈ A) (hv : diag V i ≤ 32000) :
    MR.Fourier.GaussianSplit (ι → ℝ) μ (D V μ A) (D V μ (A.erase i)) where
  ν := base μ (A.erase i)
  finite := by infer_instance
  Q := Q V (A.erase i)
  c := cross V A i
  v := diag V i
  diag := hv
  mQ := q_meas _ _
  mc := by unfold cross linear; fun_prop
  psd := by intro t u; rw [← q_overwrite V A hi]; exact q_nonneg _ _ _
  big := by
    rw [D, split_measure μ A hi,
      integral_map (measurable_overwrite i).aemeasurable (kernel_meas V A).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨t,u⟩ => ?_)
    dsimp only [kernel, MR.Fourier.gauss]
    rw [q_overwrite V A hi]
  small := rfl

def density (V : α → ι → ℝ) (μ : Measure ℝ) (A : Finset ι) (t : ι → ℝ) :=
  kernel V A t / D V μ A

def tilt (V : α → ι → ℝ) (μ : Measure ℝ) (A : Finset ι) : Measure (ι → ℝ) :=
  (base μ A).withDensity (fun t => ENNReal.ofReal (density V μ A t))

lemma density_meas (V : α → ι → ℝ) (μ : Measure ℝ) (A : Finset ι) :
    Measurable (fun t => ENNReal.ofReal (density V μ A t)) :=
  ((kernel_meas V A).div_const _).ennreal_ofReal

lemma density_nonneg (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) (t : ι → ℝ) : 0 ≤ density V μ A t :=
  div_nonneg (kernel_pos V A t).le (D_pos V μ A).le

instance tilt_prob (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) : IsProbabilityMeasure (tilt V μ A) := by
  constructor
  have hi : Integrable (density V μ A) (base μ A) := (kernel_int V A _).div_const _
  have hn : 0 ≤ᵐ[base μ A] density V μ A :=
    Filter.Eventually.of_forall (density_nonneg V μ A)
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  unfold density
  rw [integral_div]
  change ENNReal.ofReal (D V μ A / D V μ A) = 1
  rw [div_self (D_pos V μ A).ne', ENNReal.ofReal_one]

lemma tilt_integrable_iff (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) (g : (ι → ℝ) → ℝ) :
    Integrable g (tilt V μ A) ↔ Integrable (fun t => g t * kernel V A t) (base μ A) := by
  rw [tilt, integrable_withDensity_iff_integrable_smul' (density_meas _ _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun t => (ENNReal.ofReal (density V μ A t)).toReal • g t) =
      fun t => g t * kernel V A t / D V μ A := by
    funext t
    rw [ENNReal.toReal_ofReal (density_nonneg V μ A t), density, smul_eq_mul]; ring
  rw [he]
  constructor
  · intro h
    have h' := h.mul_const (D V μ A)
    simpa only [div_mul_cancel₀ _ (D_pos V μ A).ne'] using h'
  · exact fun h => h.div_const _

lemma tilt_integral (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) (g : (ι → ℝ) → ℝ) :
    (∫ t, g t ∂tilt V μ A) * D V μ A = ∫ t, g t * kernel V A t ∂base μ A := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul (density_meas _ _ _)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (density_nonneg V μ A t), density, smul_eq_mul, mul_right_comm,
    div_mul_cancel₀ _ (D_pos V μ A).ne', mul_comm]

def outside (W : Set ℝ) (i : ι) : Set (ι → ℝ) := {t | t i ∉ W}

omit [DecidableEq ι] in
lemma outside_meas {W : Set ℝ} (hW : MeasurableSet W) (i : ι) :
    MeasurableSet (outside W i) := by
  have hh : Measurable (fun t : ι → ℝ => t i) := measurable_pi_apply _
  exact hh hW.compl

/-- The exact change of variables and change of measure for a cube-truncated
test, including the restriction of the product measure. -/
theorem chart (V : α → ι → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : Finset ι) (W : Set ℝ) (g : (ι → ℝ) → ℝ) (hg : Integrable g (tilt V μ A))
    (hz : ∀ t ∈ ⋃ i ∈ A, outside W i, g t = 0) :
    (∫ t, g t ∂tilt V μ A) * D V μ A =
      ∫ v, g (extend A v) * Real.exp (-Q V A (extend A v) / 2)
        ∂(Measure.pi fun _ : A => μ.restrict W) := by
  rw [tilt_integral]
  have h := ((tilt_integrable_iff V μ A g).mp hg).aestronglyMeasurable
  unfold base at h ⊢
  rw [integral_map (measurable_extend A).aemeasurable h, ← Measure.restrict_pi_pi
    (fun _ : A => μ) (fun _ => W)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [Set.mem_univ_pi] at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have hout : extend A t ∈ ⋃ j ∈ A, outside W j :=
    Set.mem_iUnion₂.mpr ⟨i.val,i.property,by simpa [outside] using hi⟩
  rw [hz _ hout, zero_mul]

def standard (α : Type*) [Fintype α] : Measure (α → ℝ) :=
  Measure.pi (fun _ : α => gaussianReal 0 1)

instance standard_prob : IsProbabilityMeasure (standard α) := by
  unfold standard; infer_instance

lemma std_one (a : ℝ) :
    (∫ y : ℝ, Complex.exp (↑(y * a) * Complex.I) ∂gaussianReal 0 1) =
      (↑(Real.exp (-(a ^ 2) / 2)) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply] at h
  simp only [Real.inner_apply] at h
  rw [h, Complex.ofReal_exp]
  norm_num [neg_div]

lemma std_complex (b : α → ℝ) :
    (∫ y, Complex.exp (↑(∑ x, y x * b x) * Complex.I) ∂standard α) =
      (↑(Real.exp (-(∑ x, b x ^ 2) / 2)) : ℂ) := by
  unfold standard
  simp_rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (E := fun _ : α => ℝ)
    (fun i y => Complex.exp (↑(y * b i) * Complex.I)),
    ← sum_neg_distrib, sum_div, Real.exp_sum, Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => std_one (b i)

lemma std_cos (b : α → ℝ) :
    (∫ y, Real.cos (∑ x, y x * b x) ∂standard α) =
      Real.exp (-(∑ x, b x ^ 2) / 2) := by
  have hi : Integrable (fun y => Complex.exp (↑(∑ x, y x * b x) * Complex.I))
      (standard α) :=
    Integrable.of_bound (by apply Continuous.aestronglyMeasurable; fun_prop) 1
      (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hh := Complex.reCLM.integral_comp_comm hi
  rw [std_complex b, Complex.reCLM_apply, Complex.ofReal_re] at hh
  simpa only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re] using hh

lemma shift_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (A : Finset ι) (Y : ι → ℝ) (a : ℝ) :
    (∫ t, Real.cos (a + ∑ i ∈ A, t i * Y i) ∂base μ A) =
      Real.cos a * ∏ i ∈ A, MR.Fourier.cosine μ (Y i) := by
  have h : (∫ t, Complex.exp (↑(a + ∑ i ∈ A, t i * Y i) * Complex.I) ∂base μ A) =
      Complex.exp (↑a * Complex.I) * ↑(∏ i ∈ A, MR.Fourier.cosine μ (Y i)) := by
    rw [base, integral_map (measurable_extend A).aemeasurable
      (by apply Measurable.aestronglyMeasurable; fun_prop)]
    simp_rw [sum_subtype A (p := fun i => i ∈ A) (F := inferInstance) (fun i => Iff.rfl), extend_apply,
      Complex.ofReal_add, add_mul, Complex.exp_add, integral_const_mul,
      Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (E := fun _ : A => ℝ)
      (fun i v => Complex.exp (↑(v * Y i) * Complex.I)), Complex.ofReal_prod,
      prod_subtype A (p := fun i => i ∈ A) (F := inferInstance) (fun _ => Iff.rfl)]
    congr 1
    exact prod_congr rfl fun i _ => MR.Fourier.cosine_as_complex μ (Y i)
  have hi : Integrable (fun t => Complex.exp (↑(a + ∑ i ∈ A, t i * Y i) * Complex.I))
      (base μ A) :=
    Integrable.of_bound (by apply Measurable.aestronglyMeasurable; fun_prop) 1
      (Filter.Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hh := Complex.reCLM.integral_comp_comm hi
  rw [h] at hh
  simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hh

def Y (V : α → ι → ℝ) (y : α → ℝ) (i : ι) : ℝ := ∑ x, y x * V x i

def shifted (V : α → ι → ℝ) (B : Finset ι) (i : ι) (u : ℝ) (t : ι → ℝ) : ℝ :=
  Real.exp (-(∑ x, (linear V B t x + u * V x i) ^ 2) / 2)

def osc (V : α → ι → ℝ) (B : Finset ι) (i : ι) (u : ℝ)
    (t : ι → ℝ) (y : α → ℝ) : ℝ :=
  Real.cos (u * Y V y i + ∑ j ∈ B, t j * Y V y j)

omit [DecidableEq ι] in
lemma osc_integral (V : α → ι → ℝ) (B : Finset ι) (i : ι) (u : ℝ) (t : ι → ℝ) :
    (∫ y, osc V B i u t y ∂standard α) = shifted V B i u t := by
  unfold shifted
  rw [← std_cos (fun x => linear V B t x + u * V x i)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  dsimp only [osc, linear, Y]
  simp only [mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm (s := B), add_comm]
  congr 2 <;> exact sum_congr rfl fun _ _ => by
    first | ring1 | exact sum_congr rfl fun _ _ => by ring

lemma osc_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (V : α → ι → ℝ)
    (B : Finset ι) (i : ι) (u : ℝ) :
    Integrable (Function.uncurry (osc V B i u)) ((base μ B).prod (standard α)) := by
  refine Integrable.of_bound ?_ 1 ?_
  · unfold Function.uncurry osc Y
    apply Measurable.aestronglyMeasurable
    fun_prop
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _

/-- Fixing a single frequency u leaves a cosine times a product of
nonnegative Fourier tests. The random vector Y is generated from independent
standard normals, one for each row of the Gram factor. -/
theorem shifted_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (V : α → ι → ℝ) (B : Finset ι) (i : ι) (u : ℝ) :
    (∫ t, shifted V B i u t ∂base μ B) =
      ∫ y, Real.cos (u * Y V y i) * ∏ j ∈ B, MR.Fourier.cosine μ (Y V y j) ∂standard α := by
  simp_rw [← osc_integral]
  rw [integral_integral_swap (osc_int μ V B i u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
    shift_cos μ B (Y V y) (u * Y V y i))

theorem marginal_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hn : ∀ x, 0 ≤ MR.Fourier.cosine μ x) (V : α → ι → ℝ)
    (A : Finset ι) {i : ι} (hi : i ∈ A) (u : ℝ) :
    (∫ t, kernel V A (overwrite i (t,u)) ∂base μ (A.erase i)) ≤ D V μ (A.erase i) := by
  let B := A.erase i
  let H := fun y => ∏ j ∈ B, MR.Fourier.cosine μ (Y V y j)
  have he : (fun t => kernel V A (overwrite i (t,u))) = shifted V B i u := by
    funext t
    simp only [kernel, Q, lin_overwrite V A hi, shifted, B]
  have he0 : kernel V B = shifted V B i 0 := by
    funext t
    simp [kernel, Q, shifted]
  have hI (v : ℝ) :
      Integrable (fun y => Real.cos (v * Y V y i) * H y) (standard α) := by
    have h : (fun y => Real.cos (v * Y V y i) * H y) =
        fun y => ∫ t, osc V B i v t y ∂base μ B := by
      funext y
      exact (shift_cos μ B (Y V y) (v * Y V y i)).symm
    rw [h]
    exact (osc_int μ V B i v).integral_prod_right
  change _ ≤ D V μ B
  rw [he, D, he0, shifted_integral, shifted_integral]
  refine integral_mono (hI u) (hI 0) ?_
  intro y
  have hpos : 0 ≤ H y := prod_nonneg fun _ _ => hn _
  dsimp only
  rw [zero_mul, Real.cos_zero, one_mul]
  exact mul_le_of_le_one_left hpos (Real.cos_le_one _)

/-- Every nonnegative observable has expectation bounded by the
corresponding one-dimensional expectation divided by the deletion constant. -/
theorem marginal (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hn : ∀ x, 0 ≤ MR.Fourier.cosine μ x) (V : α → ι → ℝ)
    (A : Finset ι) {i : ι} (hi : i ∈ A) (hv : diag V i ≤ 32000)
    {b : ℝ} (hb : 0 < b) (hbdef : b = ∫ u, Real.exp (-16000 * u ^ 2) ∂μ)
    (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ u, 0 ≤ g u) (hgi : Integrable g μ) :
    Integrable (fun t => g (t i)) (tilt V μ A) ∧
      (∫ t, g (t i) ∂tilt V μ A) ≤ (∫ u, g u ∂μ) / b := by
  let B := A.erase i
  let F := fun t => g (t i) * kernel V A t
  let J := fun p : (ι → ℝ) × ℝ => g p.2 * kernel V A (overwrite i p)
  have hs : b * D V μ B ≤ D V μ A := by
    rw [hbdef]
    exact (split V μ A hi hv).delete
  have hF : Measurable F :=
    (hg.comp (measurable_pi_apply i)).mul (kernel_meas V A)
  have hJ : Integrable J ((base μ B).prod μ) :=
    (hgi.comp_snd _).mul_bdd ((kernel_meas V A).comp
      (measurable_overwrite i)).aestronglyMeasurable (c := 1)
      (Filter.Eventually.of_forall fun p => kernel_bound V A (overwrite i p))
  have hcomp : F ∘ overwrite i = J := by
    funext p
    simp [F,J,overwrite]
  constructor
  · rw [tilt_integrable_iff]
    change Integrable F _
    rw [split_measure μ A hi, integrable_map_measure hF.aestronglyMeasurable
      (measurable_overwrite i).aemeasurable, hcomp]
    exact hJ
  · rw [← mul_le_mul_iff_left₀ (D_pos V μ A), tilt_integral]
    have hmap : (∫ t, F t ∂base μ A) = ∫ p, J p ∂(base μ B).prod μ := by
      rw [split_measure μ A hi,
        integral_map (measurable_overwrite i).aemeasurable hF.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrFun hcomp p)
    calc
      _ = ∫ p, J p ∂(base μ B).prod μ := hmap
      _ = ∫ u, ∫ t, J (t,u) ∂base μ B ∂μ := integral_prod_symm J hJ
      _ ≤ ∫ u, g u * D V μ B ∂μ := by
        apply integral_mono hJ.integral_prod_right (hgi.mul_const _)
        intro u
        dsimp only [J]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (marginal_bound μ hn V A hi u) (hg0 u)
      _ = (∫ u, g u ∂μ) / b * (b * D V μ B) := by
        rw [integral_mul_const, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
      _ ≤ (∫ u, g u ∂μ) / b * D V μ A :=
        mul_le_mul_of_nonneg_left hs (div_nonneg (integral_nonneg hg0) hb.le)

theorem marginal_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hn : ∀ x, 0 ≤ MR.Fourier.cosine μ x) (V : α → ι → ℝ)
    (A : Finset ι) {i : ι} (hi : i ∈ A) (hv : diag V i ≤ 32000)
    {b : ℝ} (hb : 0 < b) (hbdef : b = ∫ u, Real.exp (-16000 * u ^ 2) ∂μ)
    (himom : Integrable (fun u => |u| ^ 3) μ) :
    Integrable (fun t => |t i| ^ 3) (tilt V μ A) ∧
      (∫ t, |t i| ^ 3 ∂tilt V μ A) ≤ (∫ u, |u| ^ 3 ∂μ) / b :=
  marginal μ hn V A hi hv hb hbdef (fun u => |u| ^ 3) (by fun_prop)
    (fun _ => by positivity) himom

theorem marginal_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hn : ∀ x, 0 ≤ MR.Fourier.cosine μ x) (V : α → ι → ℝ)
    (A : Finset ι) {i : ι} (hi : i ∈ A) (hv : diag V i ≤ 32000)
    {b : ℝ} (hb : 0 < b) (hbdef : b = ∫ u, Real.exp (-16000 * u ^ 2) ∂μ)
    {W : Set ℝ} (hW : MeasurableSet W) :
    (tilt V μ A).real (outside W i) ≤ μ.real Wᶜ / b := by
  let g : ℝ → ℝ := Wᶜ.indicator (fun _ => 1)
  have h0 : ∀ u, 0 ≤ g u := by intro u; simp [g, Set.indicator]; split <;> norm_num
  have h := (marginal μ hn V A hi hv hb hbdef g (measurable_const.indicator hW.compl)
    h0 ((integrable_const _).indicator hW.compl)).2
  rw [← integral_indicator_one (μ := tilt V μ A) (outside_meas hW i),
    ← integral_indicator_one (μ := μ) hW.compl]
  exact h

theorem lift_band (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Finset ι)
    {W : Set ℝ} (hW : MeasurableSet W) :
    ∀ᵐ v ∂(Measure.pi fun _ : A => μ.restrict W), extend A v ∉ ⋃ i ∈ A, outside W i := by
  rw [← Measure.restrict_pi_pi (fun _ : A => μ) (fun _ => W)]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ : A => hW))] with v hv
  intro hout
  obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hout
  have h := Set.mem_univ_pi.mp hv ⟨i,hi⟩
  exact hx (by simpa [extend, hi] using h)

end MR.Gaussian
end
end

/-! # LocalFourier -/
section
/-! ## From projected cumulants to a positive probability on one cell pair -/
noncomputable section
namespace MR.LocalFourier
open MeasureTheory Finset Characteristic Gaussian Frequency

variable {Ω : Type} [Fintype Ω] {r : ℕ} {lam : ℝ} {w : Ω → ℝ}
    {X Z : Ω → Fin r → ℝ} {A : Finset (Fin r)}
    {v : Fin r → ℝ} {ρ : ℝ}

def V (w : Ω → ℝ) (X : Ω → Fin r → ℝ) (x : Ω) (i : Fin r) :=
  Real.sqrt (w x) * X x i

theorem diag_eq (hw : ∀ x, 0 ≤ w x) (X : Ω → Fin r → ℝ) (i : Fin r) :
    diag (V w X) i = cov univ w X i i := by
  refine sum_congr rfl fun x _ => ?_
  rw [V, mul_pow, Real.sq_sqrt (hw x), sq, mul_assoc]

theorem q_eq (hw : ∀ x, 0 ≤ w x) (X : Ω → Fin r → ℝ)
    (A : Finset (Fin r)) (t : Fin r → ℝ) :
    Q (V w X) A t = raw univ w (proj A X t) 2 := by
  refine sum_congr rfl fun x _ => ?_
  have he : linear (V w X) A t x = Real.sqrt (w x) * proj A X t x := by
    simp only [linear, V, proj, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he, mul_pow, Real.sq_sqrt (hw x)]

def off (ρ : ℝ) (A : Finset (Fin r)) := ⋃ i ∈ A, Gaussian.outside (band ρ) i

def realRatio (w : Ω → ℝ) (X : Ω → Fin r → ℝ) (ρ : ℝ) (A : Finset (Fin r)) :=
  (off ρ A)ᶜ.indicator (fun t => Real.exp (Q (V w X) A t / 2) *
    ∑ x, w x * Real.cos (proj A X t x))

theorem ratio_meas (w : Ω → ℝ) (X : Ω → Fin r → ℝ) (ρ : ℝ) (A : Finset (Fin r)) :
    Measurable (realRatio w X ρ A) := by
  have ho : MeasurableSet (off ρ A) :=
    MeasurableSet.biUnion A.countable_toSet fun i _ => outside_meas (band_meas _) i
  refine Measurable.indicator ?_ ho.compl
  have := q_meas (V w X) A
  unfold proj
  fun_prop

def phase (w : Ω → ℝ) (X : Ω → Fin r → ℝ) (A : Finset (Fin r)) :=
  Fourier.cubic (A ×ˢ (A ×ˢ A)) (third univ w X) (fun i (t : Fin r → ℝ) => t i)

/-- Quantitative requirements on the conditional, centred distribution. -/
structure Estimates (lam ρ : ℝ) (w : Ω → ℝ) (X : Ω → Fin r → ℝ) : Prop where
  variance : ∀ i, cov univ w X i i ≤ 32000
  cubic : (∑ j, |third univ w X j|) ≤ 64000 / lam
  projection : ∀ A : Finset (Fin r), ∀ t : Fin r → ℝ, (∀ i ∈ A, |t i| ≤ ρ) →
    ∀ j, 2 ≤ j → j ≤ 2 * r^2 →
      |scalar univ w (proj A X t) j| ≤
        1000 * lam^2 * (r:ℝ)^3 * (4 * ρ / (lam * r))^j

theorem inside (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hc : ∀ i, ∑ x, w x * X x i = 0) (hr : 2 ≤ r)
    (hρ : 10000000 ≤ ρ) (hr5 : ρ ^ 5 = (r:ℝ)) (hl : 1 ≤ lam)
    (hb : Estimates lam ρ w X) (t : Fin r → ℝ) (ht : t ∉ off ρ A) :
    |realRatio w X ρ A t - Real.cos (phase w X A t)| ≤ 1024001 / ρ := by
  have ht' : ∀ i ∈ A, |t i| ≤ ρ := by
    intro i hi
    by_contra hno
    exact ht (Set.mem_biUnion hi (show t ∈ Gaussian.outside (band ρ) i from hno))
  rw [realRatio,Set.indicator_of_mem (Set.mem_compl ht),q_eq hw,proj_square]
  exact projected_cube_rate A t (fun x _ => hw x) hw1 (fun i _ => hc i)
    hr (by linarith) hr5 hl (hb.projection A t ht')

theorem identity (w : Ω → ℝ) (X : Ω → Fin r → ℝ) (ρ : ℝ) (A : Finset (Fin r)) :
    ∀ᵐ z ∂(Measure.pi fun _ : A => law.restrict (band ρ)),
      realRatio w X ρ A (extend A z) * Real.exp (-Q (V w X) A (extend A z) / 2) =
        ∑ x, w x * Real.cos (∑ i : A, z i * X x i) := by
  filter_upwards [lift_band law A (band_meas ρ)] with z hz
  have ho : extend A z ∈ (off ρ A)ᶜ := hz
  rw [realRatio, Set.indicator_of_mem ho, mul_right_comm, ← Real.exp_add,
    neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [proj, ← sum_coe_sort]
  simp only [extend_apply]

theorem lower (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hm : ∀ i, -(1/100000:ℝ) ≤ v i) (hc : ∀ i, ∑ x, w x * X x i = 0)
    (hX : ∀ x i, X x i = Z x i - v i)
    (hr : 2 ≤ r) (hρ : 10000000 ≤ ρ) (hr5 : ρ^5 = (r:ℝ))
    (hl : lambdaMin ≤ lam)
    (he : 1024001 / ρ + 3 * ((1 + tail ρ / b)^r - 1) ≤ 1 / 4)
    (hb : Estimates lam ρ w X) :
    b^r/2 ≤ Fourier.success univ univ w Z := by
  have hd (i : Fin r) : diag (V w X) i ≤ 32000 := by
    rw [diag_eq hw]
    exact hb.variance i
  have hmn (i : Fin r) := marginal_moment law nonnegative (V w X) univ
    (mem_univ i) (hd i) b_pos rfl (moments 3)
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hl1,hconst,_⟩ := lambda_bounds hl
  have hγ : (1 + tail ρ / b)^(@univ (Fin r) _).card - 1 ≤ (1 + tail ρ / b)^r - 1 := by simp
  have hinside := fun A => @inside Ω _ r lam w X A ρ hw hw1 hc hr hρ hr5 hl1 hb
  have hInt (A : Finset (Fin r)) : Integrable (realRatio w X ρ A) (tilt (V w X) law A) := by
    refine Integrable.of_bound (ratio_meas w X ρ A).aestronglyMeasurable
      (1+1024001/ρ) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : t ∈ off ρ A
    · rw [realRatio, Set.indicator_of_notMem (by simpa using h), abs_zero]
      positivity
    have hq := hinside A t h
    have hx := Real.abs_cos_le_one (phase w X A t)
    rw [abs_le] at hq hx ⊢
    constructor <;> linarith
  have hphase : phase w X univ =
      Fourier.cubic univ (third univ w X) (fun i (t : Fin r → ℝ) => t i) := by
    simp [phase]
  have hmain := Fourier.selection_from_fourier univ univ w Z v (band ρ) (band_meas ρ)
    (band_even ρ) (D (V w X) law) law (tilt (V w X) law) (fun _ => inferInstance)
    (fun i t => t i) univ (third univ w X) (realRatio w X ρ) (phase w X)
    (Gaussian.outside (band ρ)) b_pos (tail_nonneg ρ) (by positivity : 0 ≤ 1024001/ρ)
    (by linarith : 0 < lam) (m_nonneg 3) hconst hγ he (fun x _ => hw x)
    (fun i _ => hm i) nonnegative support le_rfl (D_empty _ _) rfl
    (fun A _ i hi => Gaussian.split _ _ A hi (hd i)) measurable_pi_apply
    (fun i => (hmn i).1) (fun i => (hmn i).2) hb.cubic hphase
    (fun i _ => outside_meas (band_meas _) i)
    (fun i hi => marginal_tail law nonnegative _ univ hi (hd i) b_pos rfl (band_meas _))
    (fun A _ => hInt A) (fun _ _ _ ht => Set.indicator_of_notMem (not_not.mpr ht) _)
    (fun A _ => hinside A) extend (fun A t => Q (V w X) A (extend A t))
    (fun A _ => chart _ _ A _) (fun A _ => by
      have h := identity w X ρ A
      simpa only [hX] using h)
  simpa only [card_univ, Fintype.card_fin] using hmain

end MR.LocalFourier
end
end

/-! # Cells -/
section
/-! Disintegration over finite partitions, including null classes. The two
indices of a pair of classes are sampled independently with the cell masses.
All subsequent tests use the same conditional law on the two endpoints. -/
noncomputable section
namespace MR.Cells
open Finset MR.Selection
open scoped Classical

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r K : ℕ}
  {w : Ω → ℝ} {π : Ω → C} {Z : Fin r → Ω → Ω → ℝ} {lam b : ℝ}

/-- The map to cell labels need not be surjective. -/
def cell (π : Ω → C) (a : C) := univ.filter fun x => π x = a

def weight (w : Ω → ℝ) (π : Ω → C) (a : C) := ∑ x ∈ cell π a, w x

/-- Use the original probability law on a cell of zero mass. Its weight
in every average over cells is zero. -/
def cond (w : Ω → ℝ) (π : Ω → C) (a : C) (x : Ω) :=
  if 0 < weight w π a then (if π x = a then w x / weight w π a else 0) else w x

def cellPair (w : Ω → ℝ) (π : Ω → C) (c : C × C) :=
  weight w π c.1 * weight w π c.2

def sample (w : Ω → ℝ) (π : Ω → C) (c : C × C) (z : Ω × Ω) :=
  cond w π c.1 z.1 * cond w π c.2 z.2

def entries (Z : Fin r → Ω → Ω → ℝ) (z : Ω × Ω) (i : Fin r) := Z i z.1 z.2

def mean (w : Ω → ℝ) (π : Ω → C) (c : C × C) (Z : Fin r → Ω → Ω → ℝ) (i : Fin r) :=
  ∑ z, sample w π c z * entries Z z i

def centered (w : Ω → ℝ) (π : Ω → C) (c : C × C) (Z : Fin r → Ω → Ω → ℝ)
    (z : Ω × Ω) (i : Fin r) := entries Z z i - mean w π c Z i

theorem law_weight (hw : Law w) (π : Ω → C) : Law (weight w π) := by
  refine ⟨fun _ => sum_nonneg fun x _ => hw.1 x, ?_⟩
  exact (sum_fiberwise univ π w).trans hw.2

omit [Fintype C] in
theorem law_cond (hw : Law w) (π : Ω → C) (a : C) : Law (cond w π a) := by
  by_cases ha : 0 < weight w π a
  · constructor
    · intro x
      simp only [cond, ite_eq_left ha]
      split
      · exact div_nonneg (hw.1 x) ha.le
      · exact le_rfl
    · simp only [cond, ite_eq_left ha, ← sum_filter, ← sum_div]
      exact div_self ha.ne'
  · have he : cond w π a = w := by funext x; simp [cond, ha]
    rw [he]
    exact hw

theorem law_cellPair (hw : Law w) (π : Ω → C) : Law (cellPair w π) := by
  have h := law_weight hw π
  refine ⟨fun c => mul_nonneg (h.1 c.1) (h.1 c.2), ?_⟩
  simp only [cellPair, Fintype.sum_prod_type, ← mul_sum, h.2, mul_one]

omit [Fintype C] in
theorem law_sample (hw : Law w) (π : Ω → C) (c : C × C) : Law (sample w π c) := by
  have h := law_cond hw π c.1
  have k := law_cond hw π c.2
  refine ⟨fun z => mul_nonneg (h.1 z.1) (k.1 z.2), ?_⟩
  simp only [sample, Fintype.sum_prod_type, ← mul_sum, k.2, mul_one, h.2]

omit [Fintype C] in
theorem centered_mean (hw : Law w) (π : Ω → C) (c : C × C)
    (Z : Fin r → Ω → Ω → ℝ) (i : Fin r) :
    ∑ z, sample w π c z * centered w π c Z z i = 0 := by
  simp only [centered, mul_sub, sum_sub_distrib, ← sum_mul, (law_sample hw π c).2,
    one_mul, mean, sub_self]

omit [Fintype C] in
theorem weighted_cond (hw : Law w) (π : Ω → C) (a : C) (x : Ω) :
    weight w π a * cond w π a x = if π x = a then w x else 0 := by
  have hn : 0 ≤ weight w π a := sum_nonneg fun y _ => hw.1 y
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    split
    · rename_i he
      have hx : x ∈ cell π a := mem_filter.mpr ⟨mem_univ _, he⟩
      have hl : w x ≤ weight w π a := single_le_sum (fun y _ => hw.1 y) hx
      exact le_antisymm (hw.1 x) (hl.trans_eq hz.symm)
    · rfl
  · simp only [cond, ite_eq_left hp]
    split
    · field_simp
    · exact mul_zero _

theorem weighted_sample (hw : Law w) (π : Ω → C) (z : Ω × Ω) :
    ∑ c, cellPair w π c * sample w π c z = w z.1 * w z.2 := by
  have h (x : Ω) : ∑ a, weight w π a * cond w π a x = w x := by
    simp [weighted_cond hw]
  rw [Fintype.sum_prod_type, ← h z.1, ← h z.2, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact mul_mul_mul_comm _ _ _ _

/-- Averaging conditional expectations over the two cell labels gives the
unconditional expectation, including every diagonal term. -/
theorem disintegrate (hw : Law w) (π : Ω → C) (f : Ω → Ω → ℝ) :
    (∑ c, cellPair w π c * ∑ z, sample w π c z * f z.1 z.2) = pairMean w f := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, weighted_sample hw, Fintype.sum_prod_type, pairMean]

omit [Fintype C] in
theorem conditional_sum {a : C} (ha : 0 < weight w π a) (f : Ω → ℝ) :
    (∑ x, cond w π a x * f x) = (∑ x ∈ cell π a, w x * f x) / weight w π a := by
  simp only [cond, ite_eq_left ha, cell, sum_filter, sum_div]
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

omit [Fintype C] in
theorem mean_eq_rectangle {c : C × C} (ha : 0 < weight w π c.1)
    (hb : 0 < weight w π c.2) (Z : Fin r → Ω → Ω → ℝ) (i : Fin r) :
    mean w π c Z i = rectangleMean w (cell π c.1) (cell π c.2) (Z i) := by
  unfold mean sample entries
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  rw [conditional_sum ha]
  simp_rw [conditional_sum hb]
  simp only [rectangleMean, mul_assoc, ← mul_sum, ← mul_div_assoc, ← sum_div]
  unfold weight
  ring

omit [Fintype C] in
/-- Restricting both endpoints to sufficiently heavy cells puts their
conditional means in the range needed by the Fourier argument. -/
theorem mean_lower (hz : Hypotheses K lam w Z) {c : C × C}
    (ha : cutMass K ≤ weight w π c.1) (hb : cutMass K ≤ weight w π c.2) (i : Fin r) :
    -(1 / 100000 : ℝ) ≤ mean w π c Z i := by
  have hp : 0 < cutMass K := Real.exp_pos _
  rw [mean_eq_rectangle (hp.trans_le ha) (hp.trans_le hb)]
  rw [show (100000 : ℝ) = 10^5 by norm_num]
  exact hz.rectangle (cell π c.1) (cell π c.2) ha hb i

def large (w : Ω → ℝ) (π : Ω → C) (K : ℕ) :=
  univ.filter (fun a => cutMass K ≤ weight w π a)

def bigPairs (w : Ω → ℝ) (π : Ω → C) (K : ℕ) :=
  large w π K ×ˢ large w π K

/-- The count of labels is allowed to include labels of zero mass. -/
theorem small_mass (w : Ω → ℝ) (π : Ω → C)
    (hc : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2)) :
    (∑ a : C with ¬ cutMass K ≤ weight w π a, weight w π a) ≤
      Real.exp (-((K : ℝ) ^ (1/8 : ℝ)) / 2) := by
  let S := univ.filter (fun a => ¬ cutMass K ≤ weight w π a)
  calc
    _ ≤ ∑ _a ∈ S, cutMass K := sum_le_sum fun _ ha => (lt_of_not_ge (mem_filter.mp ha).2).le
    _ ≤ ∑ _a : C, cutMass K := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => (Real.exp_pos _).le)
    _ = (Fintype.card C : ℝ) * cutMass K := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2) * cutMass K :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = _ := by rw [cutMass, ← Real.exp_add]; congr 1; ring

theorem upper_small {t : ℝ} (ht : 16 ≤ t) : Real.exp (-t/2) ≤ 1/8 := by
  rw [show -t/2 = -(t/2) by ring, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (t/2)])

theorem large_mass (hw : Law w) (π : Ω → C) (hk : (16 : ℝ)^8 ≤ K)
    (hc : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2)) :
    7/8 ≤ ∑ a ∈ large w π K, weight w π a := by
  have hroot : (16 : ℝ) ≤ (K : ℝ) ^ (1/8 : ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity) hk (show (0 : ℝ) ≤ 1/8 by norm_num)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 16)] at hh
    norm_num at hh
    exact hh
  have hs := (small_mass w π hc).trans (upper_small hroot)
  have h := sum_filter_add_sum_filter_not univ (fun a => cutMass K ≤ weight w π a)
    (weight w π)
  rw [(law_weight hw π).2] at h
  unfold large
  linarith

theorem bigPairs_mass (hw : Law w) (π : Ω → C) (hk : (16 : ℝ)^8 ≤ K)
    (hc : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2)) :
    3/4 ≤ ∑ c ∈ bigPairs w π K, cellPair w π c := by
  have h := large_mass hw π hk hc
  rw [bigPairs, sum_product]
  simp only [cellPair, ← mul_sum, ← sum_mul]
  nlinarith

theorem retained_mass (hw : Law w) (π : Ω → C) (hk : (16 : ℝ)^8 ≤ K)
    (hc : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2))
    {G : Finset (C × C)} (hg : 3/4 ≤ ∑ c ∈ G, cellPair w π c) :
    1/2 ≤ ∑ c ∈ G ∩ bigPairs w π K, cellPair w π c := by
  have hu := sum_le_sum_of_subset_of_nonneg (subset_univ (G ∪ bigPairs w π K))
    (fun c _ _ => (law_cellPair hw π).1 c)
  rw [(law_cellPair hw π).2] at hu
  have hadd := sum_union_inter (s₁ := G) (s₂ := bigPairs w π K) (f := cellPair w π)
  linarith [bigPairs_mass hw π hk hc]

theorem disintegrate_success (hw : Law w) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) :
    (∑ c, cellPair w π c * Fourier.success univ univ (sample w π c) (entries Z)) =
      Selection.success w Z := by
  have h := disintegrate hw π (fun x y => if ∀ i, -1 < Z i x y then (1 : ℝ) else 0)
  unfold Selection.success
  refine Eq.trans ?_ h
  refine sum_congr rfl fun c _ => congrArg (cellPair w π c * ·) ?_
  unfold Fourier.success
  refine sum_congr rfl fun z _ => ?_
  simp [entries]

/-- Keep only good pairs on which both cells have sufficient weight.
Their means are determined by the actual rectangle averages. -/
theorem average (hr : 1 ≤ r) (hk : (16 : ℝ)^8 ≤ K)
    (hb : 0 < b) (hl : Real.log (4/b) ≤ lam)
    (hw : Law w) (hz : Hypotheses K lam w Z) (π : Ω → C)
    (hc : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2))
    {G : Finset (C × C)} (hg : 3/4 ≤ ∑ c ∈ G, cellPair w π c)
    (hgood : ∀ c ∈ G, (∀ i, -(1/100000 : ℝ) ≤ mean w π c Z i) →
      b^r/2 ≤ Fourier.success univ univ (sample w π c) (entries Z)) :
    Real.exp (-(lam * r)) ≤ Selection.success w Z := by
  rw [← disintegrate_success hw π Z, ← neg_mul]
  apply Fourier.average_cells univ (G ∩ bigPairs w π K) _ _ (subset_univ _)
    (fun c _ => (law_cellPair hw π).1 c) _ (retained_mass hw π hk hc hg) hr hb hl
  · intro c hcg
    obtain ⟨hgc, hcb⟩ := mem_inter.mp hcg
    obtain ⟨h1, h2⟩ := mem_product.mp hcb
    exact hgood c hgc (mean_lower hz (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  · intro c _
    unfold Fourier.success
    apply sum_nonneg
    intro z _
    split
    · exact (law_sample hw π c).1 z
    · exact le_rfl

/-- Local input for the estimate. The conditional probability bound only
needs to hold at good pairs satisfying the conditional mean requirement. -/
structure Witness (K : ℕ) (b : ℝ) (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ) where
  C : Type
  labels : Fintype C
  π : Ω → C
  size : ((@Fintype.card C labels) : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2)
  good : Finset (C × C)
  mass : 3/4 ≤ ∑ c ∈ good, cellPair w π c
  lower : ∀ c ∈ good, (∀ i, -(1/100000 : ℝ) ≤ mean w π c Z i) →
    b^r/2 ≤ Fourier.success univ univ (sample w π c) (entries Z)

def GoodCells (r K : ℕ) (lam b : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ),
    Law w → Hypotheses K lam w Z → Nonempty (Witness K b w Z)

theorem statement (hr : 1 ≤ r) (hk : (16 : ℝ)^8 ≤ K)
    (hb : 0 < b) (hl : Real.log (4/b) ≤ lam) (h : GoodCells r K lam b) :
    Selection.Statement r K lam := by
  intro Ω _ w Z hw hz
  obtain ⟨u⟩ := h Ω w Z hw hz
  let _ := u.labels
  exact average hr hk hb hl hw hz u.π u.size u.mass u.lower

theorem threshold_large (hr : 2 ≤ r) (hl : 1 ≤ lam) :
    (16 : ℝ)^8 ≤ Selection.threshold r lam := by
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (1 : ℝ) ≤ r := by linarith
  have hpos : (0 : ℝ) < r := by linarith
  have hs := Real.log_nonneg h1
  have hcoef : (32 : ℝ) ≤ 10^8 * lam^2 * (r : ℝ)^3 := by
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl (n := 2))
      (one_le_pow₀ h1 (n := 3))]
  have hexp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    (16 : ℝ)^8 = 2^32 := by norm_num
    _ ≤ (r : ℝ)^32 := pow_le_pow_left₀ (by norm_num) h2 _
    _ = Real.exp ((32 : ℝ) * Real.log r) := by
      rw [show (32 : ℝ) = ↑(32 : ℕ) by norm_num, Real.exp_natCast_mul, Real.exp_log hpos]
    _ ≤ Selection.threshold r lam := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right hcoef hs).trans ((hexp _).trans (hexp _)))

theorem statement_of_threshold (hr : 2 ≤ r) (hl : 1 ≤ lam)
    (hk : Selection.threshold r lam ≤ K) (hb : 0 < b) (hlog : Real.log (4/b) ≤ lam)
    (h : GoodCells r K lam b) : Selection.Statement r K lam :=
  statement (by omega) ((threshold_large hr hl).trans hk) hb hlog h

/-- One universal constant b and one threshold on λ suffice. -/
theorem asymptotic {lam₀ : ℝ} (hl : 1 ≤ lam₀) (hb : 0 < b)
    (hlog : Real.log (4/b) ≤ lam₀)
    (h : ∀ lam : ℝ, lam₀ ≤ lam → ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ K : ℕ, Selection.threshold r lam ≤ K → GoodCells r K lam b) :
    Selection.AsymptoticStatement := by
  refine ⟨lam₀, hl, fun lam hl' => ?_⟩
  obtain ⟨r₀, hr₀, hgood⟩ := h lam hl'
  exact ⟨r₀, hr₀, fun r hr K hK => statement_of_threshold (hr₀.trans hr)
    (hl.trans hl') hK hb (hlog.trans hl') (hgood r hr K hK)⟩

end MR.Cells
end
end

/-! # LowOrders -/
section
/-!
# Joint cumulants in orders two and three

Every partition of at most three positions into two or more classes has
a singleton. For centred observations its block moment therefore vanishes.
Only the one-block term survives in the Möbius expansion.
-/

noncomputable section
namespace MR.Low
open Finset MR.Cumulants
open scoped Classical

section Partitions

variable {I X : Type*} [Fintype I] [Fintype X]

lemma singleton_block (hI : Fintype.card I ≤ 3) (p : Setoid I) (hp : p ≠ ⊤) :
    ∃ (B : Quotient p) (i : I), univ.filter (fun k => Quotient.mk p k = B) = {i} := by
  have ht : 1 < Fintype.card (Quotient p) := by
    rw [Fintype.one_lt_card_iff]
    by_contra! he
    exact hp (Setoid.eq_top_iff.mpr fun i j => Quotient.eq.mp (he _ _))
  by_contra h
  let S := fun B : Quotient p => univ.filter fun k => Quotient.mk p k = B
  have htwo (B : Quotient p) : 2 ≤ (S B).card := by
    have hn : 0 < (S B).card :=
      card_pos.mpr ⟨B.out, mem_filter.mpr ⟨mem_univ _, Quotient.out_eq _⟩⟩
    have hne : (S B).card ≠ 1 := fun he =>
      h ⟨B, card_eq_one.mp he⟩
    omega
  have hs : ∑ B, (S B).card = Fintype.card I := by
    simpa only [S, mem_univ, filter_true, card_univ] using
      sum_card_fiberwise_eq_card_filter univ univ (Quotient.mk p)
  have hb : ∑ _ : Quotient p, 2 ≤ ∑ B, (S B).card :=
    sum_le_sum fun B _ => htwo B
  rw [hs, sum_const, card_univ, smul_eq_mul] at hb
  omega

/-- A one-block partition gives one expectation, regardless of its size. -/
lemma top_block [Nonempty I] (Z : I → X → X → ℝ) (u v : X → ℝ) :
    blockMoment Z u v ⊤ = ∑ x, ∑ y, u x * v y * ∏ i, Z i x y := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let B := Quotient.mk (⊤ : Setoid I) i
  have he (j : I) : Quotient.mk (⊤ : Setoid I) j = B :=
    Quotient.eq.mpr (Setoid.eq_top_iff.mp rfl j i)
  unfold blockMoment
  rw [prod_eq_single_of_mem B (mem_univ _)]
  · simp only [he, filter_true]
  intro b _ h
  exact (h ((Quotient.out_eq b).symm.trans (he b.out))).elim

theorem centered_moment [Nonempty I] (hI : Fintype.card I ≤ 3)
    (Z : I → X → X → ℝ) (u v : X → ℝ)
    (hz : ∀ i, ∑ x, ∑ y, u x * v y * Z i x y = 0) :
    joint Z u v = ∑ x, ∑ y, u x * v y * ∏ i, Z i x y := by
  unfold joint cumulant
  rw [sum_eq_single_of_mem ⊤ (mem_univ _)]
  · rw [top_block, coeff, IncidenceAlgebra.mu_self, one_mul]
  intro p _ hp
  obtain ⟨B, i, hi⟩ := singleton_block hI p hp
  suffices blockMoment Z u v p = 0 by rw [this, mul_zero]
  apply prod_eq_zero (mem_univ B)
  simp only [hi, prod_singleton, hz]

end Partitions

variable {Ω C : Type} [Fintype Ω] {r : ℕ}

theorem two (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (hw : Selection.Law w) (a b : C) (I : Fin 2 → Fin r) :
    Cumulants.joint (fun i x y => Cells.centered w π (a,b) Z (x,y) (I i))
      (Cells.cond w π a) (Cells.cond w π b) =
      Characteristic.cov univ (Cells.sample w π (a,b)) (Cells.centered w π (a,b) Z)
        (I 0) (I 1) := by
  rw [centered_moment (by simp)]
  · simp only [Characteristic.cov, Fintype.sum_prod_type, Cells.sample, Fin.prod_univ_two,
      mul_assoc]
  intro i
  simpa only [Fintype.sum_prod_type, Cells.sample] using Cells.centered_mean hw π (a,b) Z (I i)

theorem three (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (hw : Selection.Law w) (a b : C) (I : Fin 3 → Fin r) :
    Cumulants.joint (fun i x y => Cells.centered w π (a,b) Z (x,y) (I i))
      (Cells.cond w π a) (Cells.cond w π b) / 6 =
      Characteristic.third univ (Cells.sample w π (a,b)) (Cells.centered w π (a,b) Z)
        (I 0, I 1, I 2) := by
  rw [centered_moment (by simp)]
  · simp only [Characteristic.third, Fintype.sum_prod_type, Cells.sample, Fin.prod_univ_three,
      mul_assoc]
  intro i
  simpa only [Fintype.sum_prod_type, Cells.sample] using Cells.centered_mean hw π (a,b) Z (I i)

end MR.Low
end
end

/-! # Good -/
section
/-!
# Passing from good pairs to the projected scalar cumulants

The frequency variables outside the selected coordinates are set to zero.
This allows a single estimate on the full cube to serve every subcube.
-/
noncomputable section
namespace MR.Norms
open Finset MR.Characteristic
open scoped Classical

variable {Ω A : Type} [Fintype Ω] {r : ℕ} {lam ρ : ℝ}
    {w : Ω → ℝ} {X : Ω → Fin r → ℝ}

variable {a b : A} {mean : A → A → Prop} {V : A → A → Fin r → ℝ}
  {C : A → A → Triple r → ℝ} {P : A → A → (d : ℕ) → Tuple r d → ℝ}

theorem Good.estimates (hg : Good mean lam V C P a b) (hρ : 0 < ρ)
    (hv : ∀ i, V a b i = cov univ w X i i)
    (hc : C a b = third univ w X)
    (hp : ∀ t : Fin r → ℝ, ∀ d, 2 ≤ d → d ≤ 2 * r ^ 2 →
      project (P a b d) t = scalar univ w (proj univ X t) d) :
    LocalFourier.Estimates lam ρ w X := by
  refine ⟨fun i => (hv i).symm.trans_le (hg.2.1 i), ?_, ?_⟩
  · rw [← hc]
    exact hg.2.2.1
  intro S t ht d hd hn
  let z := fun i => if i ∈ S then t i else 0
  have hz : ∀ i, |z i| ≤ ρ := by
    intro i
    by_cases hi : i ∈ S
    · simpa only [z, ite_eq_left hi] using ht i hi
    simp [z, hi, hρ.le]
  have he : proj S X t = proj univ X z := by
    funext x
    simp [proj, z, ite_mul]
  rw [he, ← hp z d hd hn]
  exact hg.2.2.2 d hd hn ρ hρ z hz

end MR.Norms
end
end

/-! # Sufficient -/
section
/-! ## Reassembling the analytic reduction

The input to this section is a partition and a factorial-normalised
tensor on each pair of cells. No success probability or selection
conclusion is part of the input. -/
noncomputable section
namespace MR.Sufficient
open Finset Characteristic Cells Frequency

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r K : ℕ} {lam : ℝ}
  {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {π : Ω → C}

def variance (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (a b : C) (i : Fin r) :=
  cov univ (sample w π (a,b)) (centered w π (a,b) Z) i i

def skew (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (a b : C) :=
  third univ (sample w π (a,b)) (centered w π (a,b) Z)

/-- A concrete pair of moment conditions, for the distribution of the
original random observations given the two cell labels. -/
def MomentConditions (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (lam : ℝ) : Prop :=
  ∃ P : C → C → (d : ℕ) → Norms.Tuple r d → ℝ,
    Norms.Tests (weight w π) lam (variance w π Z) (skew w π Z) P ∧
    ∀ a b (t : Fin r → ℝ) (d : ℕ), 2 ≤ d → d ≤ 2 * r ^ 2 →
      Norms.project (P a b d) t =
        scalar univ (sample w π (a,b)) (proj univ (centered w π (a,b) Z) t) d

theorem witness (hw : Selection.Law w) (hr : 2 ≤ r) (hl : lambdaMin ≤ lam)
    (hρ : 10000000 ≤ radius r)
    (he : 1024001 / radius r + 3 * ((1 + tail (radius r) / b)^r - 1) ≤ 1 / 4)
    (hsize : (Fintype.card C : ℝ) ≤ Real.exp ((K:ℝ)^(1/8:ℝ)/2))
    (h : MomentConditions w π Z lam) : Nonempty (Witness K b w Z) := by
  obtain ⟨P,hP,hp⟩ := h
  obtain ⟨G,hG,hgood⟩ := Norms.good_pairs (law_weight hw π).1 (law_weight hw π).2
    (lambda_bounds hl).1 hr hP
  refine ⟨⟨C,inferInstance,π,hsize,G,hG,?_⟩⟩
  intro c hgc hm
  have hwc := law_sample hw π c
  have hh : LocalFourier.Estimates lam (radius r) (sample w π c) (centered w π c Z) :=
    (hgood c hgc).estimates (by linarith) (fun _ => rfl) rfl (hp c.1 c.2)
  exact LocalFourier.lower hwc.1 hwc.2 hm (centered_mean hw π c Z) (fun _ _ => rfl)
    hr hρ (radius_pow r) hl he hh

def MomentPartition (r K : ℕ) (lam : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (Z : Fin r → Ω → Ω → ℝ),
    Selection.Law w → Selection.Hypotheses K lam w Z →
    ∃ (C : Type) (_ : Fintype C) (π : Ω → C),
      (Fintype.card C : ℝ) ≤ Real.exp ((K:ℝ)^(1/8:ℝ)/2) ∧ MomentConditions w π Z lam

def PartitionEstimate : Prop :=
  ∀ lam : ℝ, lambdaMin ≤ lam → ∃ n : ℕ, ∀ r : ℕ, n ≤ r →
    ∀ K : ℕ, Selection.threshold r lam ≤ K → MomentPartition r K lam

theorem selection (h : PartitionEstimate) : Selection.AsymptoticStatement := by
  obtain ⟨hl,_,hb⟩ := lambda_bounds (le_refl lambdaMin)
  refine Cells.asymptotic hl b_pos hb ?_
  intro lam hlam
  obtain ⟨n,hp⟩ := h lam hlam
  obtain ⟨m,hm,hρ⟩ := large_dimensions
  refine ⟨max n m,hm.trans (le_max_right _ _),?_⟩
  intro r hr K hk Ω _ w Z hw hz
  obtain ⟨hn,hm'⟩ := max_le_iff.mp hr
  obtain ⟨C,inst,π,hsize,h⟩ := hp r hn K hk Ω w Z hw hz
  exact witness hw (hm.trans hm') hlam (hρ r hm').1 (hρ r hm').2 hsize h
end MR.Sufficient
end
end

/-! # Tests -/
section
/-! ## Testing the signed sums of conditional cumulants -/

noncomputable section
namespace MR.Sufficient
open Finset Characteristic Cells Norms

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r K : ℕ} {lam : ℝ}
  {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {π : Ω → C}

def coeff (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (d : ℕ) (I : Tuple r d) (a b : C) :=
  Cumulants.joint (fun i => Z (I i)) (Cells.cond w π a) (Cells.cond w π b) /
    (d.factorial:ℝ)

def tensor (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (a b : C) (d : ℕ) (I : Tuple r d) := coeff w π Z d I a b

def shift (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (a b : C)
    (i : Fin r) (x y : Ω) := centered w π (a,b) Z (x,y) i

omit [Fintype C] in
theorem centered_coeff (hw : Selection.Law w) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (a b : C) {d : ℕ} (hd : 2 ≤ d) (I : Tuple r d) :
    coeff w π (shift w π Z a b) d I a b = coeff w π Z d I a b := by
  let _ : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  exact congrArg (fun x : ℝ => x / (d.factorial : ℝ))
    (Cumulants.joint_shift (law_cond hw π a).2 (law_cond hw π b).2
      (fun i => Z (I i)) (fun i => mean w π (a,b) Z (I i)))

omit [Fintype C] in
theorem diagonal_entry (hw : Selection.Law w) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (a b : C) (i : Fin r) : coeff w π Z 2 (fun _ => i) a b = variance w π Z a b i / 2 := by
  rw [← centered_coeff hw π Z a b le_rfl]
  unfold coeff variance
  rw [← Low.two w π Z hw a b (fun _ => i)]
  norm_num [Nat.factorial]
  rfl

omit [Fintype C] in
theorem cubic_entry (hw : Selection.Law w) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (a b : C) (I : Tuple r 3) : coeff w π Z 3 I a b = skew w π Z a b (I 0,I 1,I 2) := by
  rw [← centered_coeff hw π Z a b (by decide)]
  unfold coeff skew
  rw [← Low.three w π Z hw a b I]
  norm_num [Nat.factorial]
  rfl

def triples (r : ℕ) : Tuple r 3 ≃ Triple r where
  toFun I := (I 0,I 1,I 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv I := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

def Signed (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (lam : ℝ) : Prop :=
  ∀ J : Finset (Fin r), J.card = 1 ∨ J = univ →
    ∀ d, 2 ≤ d → d ≤ 2*r^2 → ∀ θ : Tuple r d → ℝ, (∀ I, |θ I| ≤ 1) →
    Cross (weight w π) (Selection.L r lam * J.card / r) d
      (fun a b => (lam * r)^d * ∑ I, (∏ i, if I i ∈ J then (1:ℝ) else 0) *
        θ I * coeff w π Z d I a b)

theorem change_test {p : C → ℝ} {x : ℝ} {d : ℕ} {F G : C → C → ℝ}
    (h : Cross p x d F) (he : F = G) : Cross p x d G := he ▸ h

theorem tests (hr : 2 ≤ r) (hw : Selection.Law w) (h : Signed w π Z lam) :
    Tests (weight w π) lam (variance w π Z) (skew w π Z) (tensor w π Z) := by
  have hr' : (0:ℝ) < r := by positivity
  have h3 : 3 ≤ 2*r^2 := by nlinarith
  have hfull : Selection.L r lam * (@univ (Fin r) _).card / r = level r lam := by
    rw [card_univ,Fintype.card_fin,mul_div_cancel_right₀ _ hr'.ne']
    rfl
  constructor
  · intro i
    have h₁ := h {i} (Or.inl (by simp)) 2 le_rfl (by omega) (fun _ => 1) (by simp)
    have hL : Selection.L r lam * ({i} : Finset (Fin r)).card / r = diagLevel r lam := by
      simp only [card_singleton,Nat.cast_one,mul_one, Selection.L, diagLevel]
      field_simp
    rw [hL] at h₁
    refine change_test h₁ ?_
    funext a b
    rw [sum_eq_single (fun _ => i)]
    · simp [diagonal_entry hw, mul_div_assoc]
    · intro I _ hne
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      have hx : (∏ j, if I j ∈ ({i} : Finset (Fin r)) then (1:ℝ) else 0) = 0 :=
        prod_eq_zero (mem_univ j) (ite_eq_right (by simpa using hj))
      rw [hx, zero_mul, zero_mul]
    · simp
  · intro σ
    have h₂ := h univ (Or.inr rfl) 3 (by decide) h3
      (fun I => Norms.sign (σ (triples r I))) (by simp [abs_sign])
    rw [hfull] at h₂
    refine change_test h₂ ?_
    funext a b
    refine congrArg (fun v => (lam * r)^3 * v) (Fintype.sum_equiv (triples r) _ _ ?_)
    intro I
    simp only [mem_univ, ite_true, prod_const_one, one_mul, cubic_entry hw]
    rfl
  · intro d hd hd' σ
    have hθ (I : Tuple r d) : |test σ I| ≤ 1 := by
      simp [test, Finset.abs_prod, abs_sign]
    have h₃ := h univ (Or.inr rfl) d hd hd' (test σ) hθ
    rw [hfull] at h₃
    simpa only [mem_univ, ite_true, prod_const_one, one_mul, tensor] using h₃

end MR.Sufficient
end
end

/-! # Spectral -/
section
/-!
# Local cut estimates and the signed decorated counting argument

The cut estimates are inputs. We replace the edges one at a time with
independent edge means. In the block graphs, all occurrences at identical
endpoints must first be combined into one monomial. Only after taking
products over the family of lists do we average over cell pairs.
-/

noncomputable section
namespace MR.Spectral
open Finset MR.Cumulants
open scoped Classical

section Cut

variable {X : Type*} [Fintype X]

def law (u : X → ℝ) : Prop := (∀ x, 0 ≤ u x) ∧ (∑ x, u x) = 1

def mean (u v : X → ℝ) (F : X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, u x * v y * F x y

def discrepancy (u v : X → ℝ) (F : X → X → ℝ) (δ : ℝ) : Prop :=
  ∀ S T : Finset X, |∑ x ∈ S, ∑ y ∈ T, u x * v y * (F x y - mean u v F)| ≤ δ

theorem linear_sign (a f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) {δ : ℝ}
    (h : ∀ S : Finset X, |∑ x ∈ S, a x| ≤ δ) :
    |∑ x, a x * f x| ≤ 2 * δ := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum : (∑ x, |a x * f x|) ≤ ∑ x, |a x| := by
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf x)
  apply hsum.trans
  let S := univ.filter fun x => 0 ≤ a x
  let T := univ.filter fun x => ¬0 ≤ a x
  have hs : (∑ x ∈ S, |a x|) = ∑ x ∈ S, a x :=
    sum_congr rfl fun _ hx => abs_of_nonneg (mem_filter.mp hx).2
  have ht : (∑ x ∈ T, |a x|) = -(∑ x ∈ T, a x) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ hx => abs_of_neg (lt_of_not_ge (mem_filter.mp hx).2)
  rw [← sum_filter_add_sum_filter_not univ (fun x => 0 ≤ a x), hs, ht, two_mul]
  exact add_le_add (le_of_abs_le (h S)) ((neg_le_abs _).trans (h T))

theorem double_sign (H : X → X → ℝ) {δ : ℝ}
    (h : ∀ S T : Finset X, |∑ x ∈ S, ∑ y ∈ T, H x y| ≤ δ)
    (f g : X → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |∑ x, ∑ y, (H x y * g y) * f x| ≤ 4 * δ := by
  simp only [← sum_mul]
  rw [show 4 * δ = 2 * (2 * δ) by ring]
  apply linear_sign _ _ hf
  intro S
  rw [sum_comm]
  simp only [← sum_mul]
  apply linear_sign _ _ hg
  intro T
  rw [sum_comm]
  exact h S T

theorem signed_cut {u v : X → ℝ} {F : X → X → ℝ} {δ : ℝ}
    (h : discrepancy u v F δ) (f g : X → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |mean u v (fun x y => (F x y - mean u v F) * (f x * g y))| ≤ 4 * δ := by
  have hh := double_sign (fun x y => u x * v y * (F x y - mean u v F)) h f g hf hg
  simpa only [mean, mul_assoc, mul_comm, mul_left_comm] using hh

end Cut

section Sampling

variable {X L R : Type*} [Fintype X] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]

def avg (u : X → ℝ) (f : X → ℝ) : ℝ := ∑ x, u x * f x

def iid (u : X → ℝ) (x : L → X) : ℝ := ∏ l, u (x l)

theorem avg_abs {u : X → ℝ} (hu : law u) {f : X → ℝ} {δ : ℝ}
    (h : ∀ x, |f x| ≤ δ) : |avg u f| ≤ δ := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ x, u x * δ := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hu.1 x)]
      exact mul_le_mul_of_nonneg_left (h x) (hu.1 x)
    _ = δ := by rw [← sum_mul, hu.2, one_mul]

theorem iid_law {u : X → ℝ} (hu : law u) : law (iid u : (L → X) → ℝ) := by
  refine ⟨fun _ => prod_nonneg fun _ _ => hu.1 _, ?_⟩
  have h := Fintype.prod_sum (fun (_ : L) (x : X) => u x)
  simpa only [iid, hu.2, prod_const_one] using h.symm

omit [Fintype X] in
theorem swap_weight (u : X → ℝ) (x : L → X) (a : L) (z : X) :
    iid u (Function.update x a z) * u (x a) = iid u x * u z := by
  unfold iid
  rw [← mul_prod_erase univ (fun l => u (Function.update x a z l)) (mem_univ a),
    ← mul_prod_erase univ (fun l => u (x l)) (mem_univ a), Function.update_self]
  have h : (∏ l ∈ univ.erase a, u (Function.update x a z l)) =
      ∏ l ∈ univ.erase a, u (x l) :=
    prod_congr rfl fun _ hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [h]
  ring

/-- Resampling one coordinate preserves the product measure. -/
theorem refresh {u : X → ℝ} (hu : law u) (a : L) (f : (L → X) → ℝ) :
    avg (iid u) f = avg (iid u) (fun x => avg u (fun z => f (Function.update x a z))) := by
  let s := fun p : (L → X) × X => (Function.update p.1 a p.2, p.1 a)
  have hs : Function.Involutive s := by
    intro p
    simp only [s, Function.update_idem, Function.update_eq_self, Function.update_self]
  let g := fun p : (L → X) × X => iid u p.1 * u p.2 * f p.1
  have hh := Equiv.sum_comp (hs.toPerm s) g
  change (∑ p, g (s p)) = ∑ p, g p at hh
  simp only [Fintype.sum_prod_type, g, s, swap_weight] at hh
  unfold avg
  simp only [mul_sum, ← mul_assoc]
  rw [hh]
  simp only [← sum_mul, ← mul_sum, hu.2, mul_one]

theorem avg_comm {Y : Type*} [Fintype Y] (u : X → ℝ) (v : Y → ℝ) (f : X → Y → ℝ) :
    avg u (fun x => avg v (fun y => f x y)) = avg v (fun y => avg u (fun x => f x y)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

def sample (u v : X → ℝ) (f : (L → X) → (R → X) → ℝ) : ℝ :=
  avg (iid u) (fun x => avg (iid v) (f x))

theorem mean_avg (u v : X → ℝ) (f : X → X → ℝ) :
    mean u v f = avg u (fun x => avg v (f x)) := by
  simp only [mean, avg, mul_sum, mul_assoc]

theorem sample_abs {u v : X → ℝ} (hu : law u) (hv : law v)
    {f : (L → X) → (R → X) → ℝ} {δ : ℝ}
    (h : ∀ x y, |f x y| ≤ δ) : |sample u v f| ≤ δ :=
  avg_abs (iid_law hu) (fun x => avg_abs (iid_law hv) (h x))

theorem sample_refresh {u v : X → ℝ} (hu : law u) (hv : law v) (a : L) (b : R)
    (f : (L → X) → (R → X) → ℝ) :
    sample u v f = sample u v (fun x y => mean u v (fun s t =>
      f (Function.update x a s) (Function.update y b t))) := by
  unfold sample
  rw [refresh hu a]
  refine congrArg (avg _) (funext fun x => ?_)
  have he (s : X) := refresh hv b (f (Function.update x a s))
  simp only [he, mean_avg]
  exact avg_comm u (iid v) (fun s y => avg v
    (fun t => f (Function.update x a s) (Function.update y b t)))

end Sampling

section Graph

variable {X L R E : Type*} [Fintype X] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]

theorem mean_abs {u v : X → ℝ} (hu : law u) (hv : law v)
    {F : X → X → ℝ} (hf : ∀ x y, |F x y| ≤ 1) :
    |mean u v F| ≤ 1 := by
  rw [mean_avg]
  exact avg_abs hu (fun x => avg_abs hv (hf x))

theorem sample_sub {f g : (L → X) → (R → X) → ℝ} {u v : X → ℝ} {c : ℝ} :
    sample u v f - c * sample u v g = sample u v (fun x y => f x y - c * g x y) := by
  simp only [sample, avg, mul_sum, mul_sub, sum_sub_distrib, mul_left_comm]

variable (l : E → L) (r : E → R) (F : E → X → X → ℝ)

/-- Distinct edges must have distinct pairs of endpoints. -/
def Simple : Prop := Function.Injective (fun i => (l i, r i))

def edges (s : Finset E) (x : L → X) (y : R → X) : ℝ :=
  ∏ i ∈ s, F i (x (l i)) (y (r i))

omit [Fintype X] [Fintype L] [Fintype R] in
theorem separate (hs : Simple l r) (hb : ∀ i x y, |F i x y| ≤ 1)
    (x : L → X) (y : R → X) {e : E} {s : Finset E} (he : e ∉ s) :
    ∃ f g : X → ℝ, (∀ a, |f a| ≤ 1) ∧ (∀ b, |g b| ≤ 1) ∧
      ∀ a b, edges l r F s (Function.update x (l e) a) (Function.update y (r e) b) =
        f a * g b := by
  let A := fun a i => if l i = l e then F i a (y (r i)) else 1
  let B := fun b i => if l i = l e then 1 else F i (x (l i)) (Function.update y (r e) b (r i))
  refine ⟨fun a => ∏ i ∈ s, A a i, fun b => ∏ i ∈ s, B b i, ?_, ?_, ?_⟩
  · intro a
    apply abs_product_bound
    intro i
    unfold A
    split_ifs <;> simp [hb]
  · intro b
    apply abs_product_bound
    intro i
    unfold B
    split_ifs <;> simp [hb]
  · intro a b
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    by_cases ha : l i = l e
    · have hh : r i ≠ r e := fun hr => he ((hs (Prod.ext ha hr)) ▸ hi)
      simp [A, B, ha, Function.update_of_ne hh]
    simp [A, B, ha]

/-- Replacing one edge costs at most four times its rectangle discrepancy. -/
theorem one_edge {u v : X → ℝ} (hu : law u) (hv : law v) (hs : Simple l r)
    (hb : ∀ i x y, |F i x y| ≤ 1) [DecidableEq E] {e : E} {s : Finset E}
    (he : e ∉ s) {δ : ℝ} (hc : discrepancy u v (F e) δ) :
    |sample u v (edges l r F (insert e s)) -
      mean u v (F e) * sample u v (edges l r F s)| ≤ 4 * δ := by
  rw [sample_sub, sample_refresh hu hv (l e) (r e)]
  apply sample_abs hu hv
  intro x y
  obtain ⟨f,g,hf,hg,h⟩ := separate l r F hs hb x y he
  have hstep (x' : L → X) (y' : R → X) :
      edges l r F (insert e s) x' y' = F e (x' (l e)) (y' (r e)) * edges l r F s x' y' :=
    prod_insert he
  simp only [hstep, Function.update_self, h, ← sub_mul]
  exact signed_cut hc f g hf hg

theorem counting {u v : X → ℝ} (hu : law u) (hv : law v) (hs : Simple l r)
    (hb : ∀ i x y, |F i x y| ≤ 1) {δ : E → ℝ} (hc : ∀ i, discrepancy u v (F i) (δ i))
    (s : Finset E) :
    |sample u v (edges l r F s) - ∏ i ∈ s, mean u v (F i)| ≤ ∑ i ∈ s, 4 * δ i := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 := (iid_law (L := L) hu).2
    have h2 := (iid_law (L := R) hv).2
    simp [sample, avg, edges, h1, h2]
  | @insert e s he ih =>
    rw [prod_insert he, sum_insert he]
    apply (abs_sub_le _ (mean u v (F e) * sample u v (edges l r F s)) _).trans
    apply add_le_add (one_edge l r F hu hv hs hb he (hc e))
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mean_abs hu hv (hb e))).trans ih

end Graph

section Blocks

variable {I X : Type*} [Fintype I] [Fintype X]

def left (p q : Setoid I) (C : Quotient (p ⊓ q)) := Quotient.mk p C.out
def right (p q : Setoid I) (C : Quotient (p ⊓ q)) := Quotient.mk q C.out

omit [Fintype I] in
theorem endpoints (p q : Setoid I) (i : I) :
    left p q (Quotient.mk (p ⊓ q) i) = Quotient.mk p i ∧
    right p q (Quotient.mk (p ⊓ q) i) = Quotient.mk q i :=
  (meet_blocks p q _ _).mp (Quotient.out_eq _)

omit [Fintype I] in
theorem simple_blocks (p q : Setoid I) : Simple (left p q) (right p q) := by
  intro C D h
  have he := (meet_blocks p q C.out D.out).mpr
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  simpa only [Quotient.out_eq] using he

def monomial (Z : I → X → X → ℝ) (p : Setoid I) (C : Quotient p) (x y : X) : ℝ :=
  ∏ i with Quotient.mk p i = C, Z i x y

omit [Fintype X] in
theorem monomial_abs (Z : I → X → X → ℝ) (hb : ∀ i x y, |Z i x y| ≤ 1)
    (p : Setoid I) (C : Quotient p) (x y : X) : |monomial Z p C x y| ≤ 1 :=
  abs_product_bound _ (fun i => hb i x y) _

omit [Fintype X] in
/-- Group parallel occurrences first. The meet is exactly the edge set
of the resulting simple graph. -/
theorem combine (Z : I → X → X → ℝ) (p q : Setoid I)
    (x : Quotient p → X) (y : Quotient q → X) :
    edges (left p q) (right p q) (monomial Z (p ⊓ q)) univ x y =
      ∏ i, Z i (x (Quotient.mk p i)) (y (Quotient.mk q i)) := by
  unfold edges monomial
  conv_rhs => rw [← prod_fiberwise univ (Quotient.mk (p ⊓ q))]
  apply prod_congr rfl
  intro C _
  apply prod_congr rfl
  intro i hi
  rw [← (mem_filter.mp hi).2, (endpoints p q i).1, (endpoints p q i).2]

theorem graph_sample (Z : I → X → X → ℝ) (u v : X → ℝ) (p q : Setoid I) :
    graphTerm Z u v p q =
      sample u v (edges (left p q) (right p q) (monomial Z (p ⊓ q)) univ) := by
  simp only [sample, avg, graphTerm, draw, iid, mul_sum, mul_assoc, combine]

theorem block_counting {u v : X → ℝ} (hu : law u) (hv : law v)
    {Z : I → X → X → ℝ} (hb : ∀ i x y, |Z i x y| ≤ 1) (p q : Setoid I)
    {δ : Quotient (p ⊓ q) → ℝ}
    (hc : ∀ C, discrepancy u v (monomial Z (p ⊓ q) C) (δ C)) :
    |blockMoment Z u v (p ⊓ q) - graphTerm Z u v p q| ≤ ∑ C, 4 * δ C := by
  rw [abs_sub_comm, graph_sample]
  exact counting _ _ _ hu hv (simple_blocks p q) (monomial_abs Z hb _) hc univ

theorem block_abs {u v : X → ℝ} (hu : law u) (hv : law v)
    {Z : I → X → X → ℝ} (hb : ∀ i x y, |Z i x y| ≤ 1) (p : Setoid I) :
    |blockMoment Z u v p| ≤ 1 :=
  abs_product_bound (fun C => mean u v (monomial Z p C))
    (fun C => mean_abs hu hv (monomial_abs Z hb p C)) _

theorem graph_abs {u v : X → ℝ} (hu : law u) (hv : law v)
    {Z : I → X → X → ℝ} (hb : ∀ i x y, |Z i x y| ≤ 1) (p q : Setoid I) :
    |graphTerm Z u v p q| ≤ 1 := by
  rw [graph_sample]
  apply sample_abs hu hv
  intro x y
  rw [combine]
  exact abs_product_bound _ (fun i => hb i _ _) _

end Blocks

section Averaging

variable {A X I J : Type*} [Fintype A] [Fintype X] [Fintype I] [Fintype J]

theorem pair_mono {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) {f g : A → A → ℝ}
    (h : ∀ a b, f a b ≤ g a b) : pair w f ≤ pair w g :=
  sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h a b) (mul_nonneg (hw a) (hw b))

theorem pair_sum_le (w : A → ℝ) (f : I → A → A → ℝ) (δ : I → ℝ)
    (h : ∀ i, pair w (f i) ≤ δ i) : pair w (fun a b => ∑ i, f i a b) ≤ ∑ i, δ i := by
  have he := pair_sum w (fun _ : I => 1) f
  simp only [one_mul] at he
  rw [he]
  exact sum_le_sum fun i _ => h i

/-- The cut supremum is taken inside each cell pair. The number δ is
the bound on its weighted average. -/
def LocalCut (w : A → ℝ) (u : A → X → ℝ) (F : X → X → ℝ) (δ : ℝ) : Prop :=
  ∃ d : A → A → ℝ, (∀ a b, discrepancy (u a) (u b) F (d a b)) ∧ pair w d ≤ δ

theorem averaged_blocks {w : A → ℝ} {u : A → X → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hu : ∀ a, law (u a)) {Z : I → X → X → ℝ} (hb : ∀ i x y, |Z i x y| ≤ 1)
    (p q : Setoid I) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ C, LocalCut w u (monomial Z (p ⊓ q) C) δ) :
    pair w (fun a b => |blockMoment Z (u a) (u b) (p ⊓ q) -
      graphTerm Z (u a) (u b) p q|) ≤ 4 * Fintype.card I * δ := by
  unfold LocalCut at hc
  choose d hd hmean using hc
  have hh := pair_sum w (fun _ : Quotient (p ⊓ q) => 4) d
  apply (pair_mono hw (fun a b =>
    block_counting (hu a) (hu b) hb p q (fun C => hd C a b))).trans
  rw [hh]
  calc
    _ ≤ ∑ _ : Quotient (p ⊓ q), 4 * δ := sum_le_sum fun C _ =>
      mul_le_mul_of_nonneg_left (hmean C) (by norm_num)
    _ = 4 * Fintype.card (Quotient (p ⊓ q)) * δ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fintype.card_quotient_le _))
        (by norm_num)) hδ

omit [Fintype J] in
theorem product_diff {f g : J → ℝ} (hf : ∀ j, |f j| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    (s : Finset J) : |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| ≤ ∑ j ∈ s, |f j - g j| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    apply (abs_sub_le _ (g j * ∏ i ∈ s, f i) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_product_bound _ hf s))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg j)).trans ih)

/-- A single disjoint-union estimate. The same cells a,b are used for
all lists. Only the point-samples within those cells are independent. -/
theorem bounded_counts {B : J → Type*} [∀ j, Fintype (B j)]
    {w : A → ℝ} {u : A → X → ℝ} (hw : ∀ a, 0 ≤ w a) (hu : ∀ a, law (u a))
    {Z : ∀ j, B j → X → X → ℝ} (hb : ∀ j i x y, |Z j i x y| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ j (p : Setoid (B j)) C, LocalCut w u (monomial (Z j) p C) δ) :
    Counts w u Z (4 * (∑ j, (Fintype.card (B j) : ℝ)) * δ) := by
  intro p q
  apply (pair_mono hw (fun a b => product_diff
    (fun j => block_abs (hu a) (hu b) (hb j) (p j ⊓ q j))
    (fun j => graph_abs (hu a) (hu b) (hb j) (p j) (q j)) univ)).trans
  rw [mul_sum, sum_mul]
  apply pair_sum_le
  intro j
  exact averaged_blocks hw hu (hb j) (p j) (q j) hδ (hc j _)

end Averaging

section Truncation

/-- Zero truncation and normalisation, applied to each occurrence. -/
def normed (H z : ℝ) := if |z| ≤ H then z / H else 0

def tail (D : ℕ) (H z : ℝ) := if H < |z| then |z|^D else 0

theorem normed_abs {H : ℝ} (hH : 1 ≤ H) (z : ℝ) : |normed H z| ≤ 1 := by
  have hp : 0 < H := by linarith
  unfold normed
  split_ifs with h
  · rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).mpr h
  simp

theorem tail_nonneg (D : ℕ) (H z : ℝ) : 0 ≤ tail D H z := by
  unfold tail
  split_ifs <;> positivity

theorem truncate_product {I : Type*} (s : Finset I) (f : I → ℝ)
    {D : ℕ} (hD : s.card ≤ D) {H : ℝ} (hH : 1 ≤ H) :
    |(∏ i ∈ s, f i) - H^s.card * ∏ i ∈ s, normed H (f i)| ≤ ∑ i ∈ s, tail D H (f i) := by
  have hp : 0 < H := by linarith
  by_cases h : ∀ i ∈ s, |f i| ≤ H
  · have he : (∏ i ∈ s, normed H (f i)) = (∏ i ∈ s, f i) / H^s.card := by
      rw [← prod_const H (s := s), ← prod_div_distrib]
      exact prod_congr rfl fun i hi => by simp [normed, h i hi]
    rw [he, mul_div_cancel₀ _ (by positivity : H^s.card ≠ 0), sub_self, abs_zero]
    exact sum_nonneg fun i _ => tail_nonneg _ _ _
  push Not at h
  obtain ⟨i,hi,hbig⟩ := h
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image (fun k => |f k|) ⟨i, hi⟩
  have hjbig : H < |f j| := hbig.trans_le (hmax i hi)
  have hz : ∏ k ∈ s, normed H (f k) = 0 :=
    prod_eq_zero hi (by simp [normed, not_le.mpr hbig])
  rw [hz, mul_zero, sub_zero, abs_prod]
  have hh (t : Finset I) (ht : t ⊆ s) : ∏ k ∈ t, |f k| ≤ |f j|^t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hmax a (ht (mem_insert_self _ _)))
        (ih ((subset_insert _ _).trans ht)) (prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
  refine (hh s Subset.rfl).trans ((pow_le_pow_right₀ (hH.trans hjbig.le) hD).trans ?_)
  have hh' := single_le_sum (s := s) (f := fun k => tail D H (f k))
    (fun _ _ => tail_nonneg _ _ _) hj
  simpa only [show tail D H (f j) = |f j|^D by simp [tail, hjbig]] using hh'

variable {J : Type*} [Fintype J] {B : J → Type*} [∀ j, Fintype (B j)]
  {Y : J → Type*} [∀ j, Fintype (Y j)]

/-- Marginals of a dependent finite product law. -/
theorem product_marginal (w : ∀ j, Y j → ℝ) (hw : ∀ j, law (w j))
    (j : J) (f : Y j → ℝ) :
    (∑ y : ∀ i, Y i, (∏ i, w i (y i)) * f (y j)) = avg (w j) f := by
  let g := Function.update w j (fun z => w j z * f z)
  have h1 (y : ∀ i, Y i) : (∏ i, g i (y i)) = (∏ i, w i (y i)) * f (y j) := by
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ
      (fun i => w i (y i)) (mem_univ j)]
    have he : (∏ i ∈ univ.erase j, g i (y i)) = ∏ i ∈ univ.erase j, w i (y i) :=
      prod_congr rfl fun _ hi => by unfold g; rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [he]
    unfold g
    rw [Function.update_self]
    ring
  simp_rw [← h1]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, ∑ z, g i z) = 1 := by
    refine prod_eq_one fun i hi => ?_
    unfold g
    rw [Function.update_of_ne (mem_erase.mp hi).1]
    exact (hw i).2
  rw [he, mul_one]
  unfold g avg
  rw [Function.update_self]

theorem truncate_independent (w : ∀ j, Y j → ℝ) (hw : ∀ j, law (w j))
    (F : ∀ j, B j → Y j → ℝ) {D : ℕ} (hD : (∑ j, Fintype.card (B j)) ≤ D)
    {H : ℝ} (hH : 1 ≤ H) :
    |(∏ j, avg (w j) (fun y => ∏ i, F j i y)) -
      H^(∑ j, Fintype.card (B j)) *
      ∏ j, avg (w j) (fun y => ∏ i, normed H (F j i y))| ≤
      ∑ j, ∑ i, avg (w j) (fun y => tail D H (F j i y)) := by
  have hpoint (y : ∀ j, Y j) :
      |(∏ j, ∏ i, F j i (y j)) - H^(∑ j, Fintype.card (B j)) *
       ∏ j, ∏ i, normed H (F j i (y j))| ≤ ∑ j, ∑ i, tail D H (F j i (y j)) := by
    have h := truncate_product (univ : Finset (Sigma B))
      (fun z => F z.1 z.2 (y z.1)) (D := D)
      (by simpa only [card_univ, Fintype.card_sigma] using hD) hH
    simpa only [Fintype.prod_sigma, Fintype.sum_sigma, card_univ, Fintype.card_sigma] using h
  conv_lhs =>
    simp only [avg, Fintype.prod_sum, prod_mul_distrib, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ y : ∀ i, Y i, (∏ i, w i (y i)) *
        ∑ j, ∑ i, tail D H (F j i (y j)) := by
      apply sum_le_sum
      intro y _
      have hp : 0 ≤ ∏ i, w i (y i) := prod_nonneg fun i _ => (hw i).1 _
      rw [mul_left_comm (H^_), ← mul_sub, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hpoint y) hp
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact product_marginal w hw j (fun y => tail D H (F j i y))

end Truncation

section GraphTruncation

variable {I X J : Type*} [Fintype I] [Fintype X] [Fintype J]
  {B : J → Type*} [∀ j, Fintype (B j)]

def config (p q : Setoid I) (u v : X → ℝ) (z : (Quotient p → X) × (Quotient q → X)) : ℝ :=
  draw p u z.1 * draw q v z.2

theorem config_law (p q : Setoid I) {u v : X → ℝ} (hu : law u) (hv : law v) :
    law (config p q u v) := by
  have h1 := iid_law (L := Quotient p) hu
  have h2 := iid_law (L := Quotient q) hv
  refine ⟨fun z => mul_nonneg (h1.1 z.1) (h2.1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  change (∑ x : Quotient p → X, ∑ y : Quotient q → X, iid u x * iid v y) = 1
  rw [← sum_mul_sum, h1.2, h2.2, one_mul]

theorem avg_config (p q : Setoid I) (u v : X → ℝ)
    (f : (Quotient p → X) × (Quotient q → X) → ℝ) :
    avg (config p q u v) f = sample u v (fun x y => f (x, y)) := by
  simp only [sample, avg, config, Fintype.sum_prod_type, draw, iid, mul_sum, mul_assoc]

theorem marginal_config (p q : Setoid I) {u v : X → ℝ} (hu : law u) (hv : law v)
    (i : I) (f : X → X → ℝ) :
    avg (config p q u v) (fun z => f (z.1 (Quotient.mk p i)) (z.2 (Quotient.mk q i))) =
      mean u v f := by
  rw [avg_config, sample_refresh hu hv (Quotient.mk p i) (Quotient.mk q i)]
  have h1 := (iid_law (L := Quotient p) hu).2
  have h2 := (iid_law (L := Quotient q) hv).2
  simp only [Function.update_self, sample, avg, ← sum_mul, h1, h2, one_mul]

theorem graph_config (Z : I → X → X → ℝ) (p q : Setoid I) (u v : X → ℝ) :
    graphTerm Z u v p q = avg (config p q u v) (fun z =>
      ∏ i, Z i (z.1 (Quotient.mk p i)) (z.2 (Quotient.mk q i))) := by
  simp only [graphTerm, config, avg, Fintype.sum_prod_type]

/-- With identical partitions, distinct blocks use independent endpoints. -/
theorem diagonal_graph (Z : I → X → X → ℝ) (p : Setoid I) (u v : X → ℝ) :
    blockMoment Z u v p = graphTerm Z u v p p := by
  have he (x y : Quotient p → X) : (∏ C, monomial Z p C (x C) (y C)) =
      ∏ i, Z i (x (Quotient.mk p i)) (y (Quotient.mk p i)) := by
    conv_rhs => rw [← prod_fiberwise univ (Quotient.mk p)]
    apply prod_congr rfl
    intro C _
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  change (∏ C, ∑ x, ∑ y, u x * v y * monomial Z p C x y) = _
  rw [Fintype.prod_sum]
  unfold graphTerm
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib, he, draw]

def bounded (H : ℝ) (Z : I → X → X → ℝ) (i : I) (x y : X) : ℝ := normed H (Z i x y)

theorem truncate_graphs {u v : X → ℝ} (hu : law u) (hv : law v)
    (Z : ∀ j, B j → X → X → ℝ) (p q : ∀ j, Setoid (B j))
    {D : ℕ} (hD : (∑ j, Fintype.card (B j)) ≤ D) {H : ℝ} (hH : 1 ≤ H) :
    |(∏ j, graphTerm (Z j) u v (p j) (q j)) -
      H^(∑ j, Fintype.card (B j)) *
      ∏ j, graphTerm (bounded H (Z j)) u v (p j) (q j)| ≤
      ∑ j, ∑ i, mean u v (fun x y => tail D H (Z j i x y)) := by
  let w := fun j => config (p j) (q j) u v
  let F := fun j (i : B j) (z : (Quotient (p j) → X) × (Quotient (q j) → X)) =>
    Z j i (z.1 (Quotient.mk (p j) i)) (z.2 (Quotient.mk (q j) i))
  have h := truncate_independent w (fun j => config_law (p j) (q j) hu hv) F hD hH
  simp only [graph_config, bounded]
  apply h.trans
  apply le_of_eq
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  exact marginal_config (p j) (q j) hu hv i (fun x y => tail D H (Z j i x y))

end GraphTruncation

section CutTransfer

variable {X A : Type*} [Fintype X] [Fintype A]

def box (u v : X → ℝ) (S T : Finset X) (F : X → X → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ T, u x * v y * (F x y - mean u v F)

theorem mean_mono {u v : X → ℝ} (hu : law u) (hv : law v) {F G : X → X → ℝ}
    (h : ∀ x y, F x y ≤ G x y) : mean u v F ≤ mean u v G :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hu.1 _) (hv.1 _))

theorem mean_abs_le {u v : X → ℝ} (hu : law u) (hv : law v) (F : X → X → ℝ) :
    |mean u v F| ≤ mean u v (fun x y => |F x y|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hu.1 x) (hv.1 y))]

theorem box_bound {u v : X → ℝ} (hu : law u) (hv : law v) (F : X → X → ℝ)
    (S T : Finset X) : |box u v S T F| ≤ 2 * mean u v (fun x y => |F x y|) := by
  let D := fun x y => u x * v y * (|F x y| + |mean u v F|)
  have hp : ∀ x y, 0 ≤ D x y := fun x y =>
    mul_nonneg (mul_nonneg (hu.1 x) (hv.1 y)) (by positivity)
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ T, D x y := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      have hxy := mul_nonneg (hu.1 x) (hv.1 y)
      rw [abs_mul, abs_of_nonneg hxy]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hxy
    _ ≤ ∑ x, ∑ y, D x y := by
      refine (sum_le_sum (fun x (_ : x ∈ S) =>
        sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun y _ _ => hp x y))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun x _ _ => sum_nonneg fun y _ => hp x y)
    _ = mean u v (fun x y => |F x y|) + |mean u v F| := by
      simp only [D, mul_add, sum_add_distrib]
      congr 1
      simp only [← sum_mul, ← mul_sum, hu.2, hv.2, mul_one, one_mul]
    _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl (mean_abs_le hu hv F)

theorem cut_perturb {u v : X → ℝ} (hu : law u) (hv : law v)
    {F G : X → X → ℝ} {δ c τ : ℝ} (hc : 1 ≤ c)
    (hd : discrepancy u v F δ)
    (hτ : mean u v (fun x y => |F x y - c * G x y|) ≤ τ) :
    discrepancy u v G (δ + 2 * τ) := by
  intro S T
  have he : box u v S T (fun x y => F x y - c * G x y) =
      box u v S T F - c * box u v S T G := by
    have hm : mean u v (fun x y => F x y - c * G x y) = mean u v F - c * mean u v G := by
      simp only [mean, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
    unfold box
    rw [hm]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  have hb := (box_bound hu hv (fun x y => F x y - c * G x y) S T).trans
    (mul_le_mul_of_nonneg_left hτ (by norm_num))
  rw [he] at hb
  change |box u v S T G| ≤ _
  calc
    _ ≤ c * |box u v S T G| := le_mul_of_one_le_left (abs_nonneg _) hc
    _ = |box u v S T F - (box u v S T F - c * box u v S T G)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (hd S T) hb)

theorem pair_add_scale (w : A → ℝ) (F G : A → A → ℝ) (c : ℝ) :
    pair w (fun a b => F a b + c * G a b) = pair w F + c * pair w G := by
  simp only [pair, mul_add, sum_add_distrib, mul_sum, mul_left_comm]

theorem local_perturb {w : A → ℝ} {u : A → X → ℝ} (hu : ∀ a, law (u a))
    {F G : X → X → ℝ} {δ c τ : ℝ} (hc : 1 ≤ c)
    (hd : LocalCut w u F δ) {E : A → A → ℝ} (hE : pair w E ≤ τ)
    (hτ : ∀ a b, mean (u a) (u b) (fun x y => |F x y - c * G x y|) ≤ E a b) :
    LocalCut w u G (δ + 2 * τ) := by
  obtain ⟨d,hd,havg⟩ := hd
  refine ⟨fun a b => d a b + 2 * E a b, fun a b =>
    cut_perturb (hu a) (hu b) hc (hd a b) (hτ a b), ?_⟩
  rw [pair_add_scale]
  exact add_le_add havg (mul_le_mul_of_nonneg_left hE (by norm_num))

end CutTransfer

section Unbounded

variable {J A X : Type*} [Fintype J] [Fintype A] [Fintype X]
  {B : J → Type*} [∀ j, Fintype (B j)]

/-- The sum of marginal tail costs. No independence assumption on
occurrences or on colours enters this quantity. -/
def tailMass (D : ℕ) (H : ℝ) (Z : ∀ j, B j → X → X → ℝ) (u v : X → ℝ) :=
  ∑ j, ∑ i, mean u v (fun x y => tail D H (Z j i x y))

theorem monomial_error {u v : X → ℝ} (hu : law u) (hv : law v)
    (Z : ∀ j, B j → X → X → ℝ) {D : ℕ} (hD : (∑ j, Fintype.card (B j)) ≤ D)
    {H : ℝ} (hH : 1 ≤ H) (j : J) (p : Setoid (B j)) (C : Quotient p) :
    ∃ c : ℝ, 1 ≤ c ∧ mean u v (fun x y =>
      |monomial (Z j) p C x y - c * monomial (bounded H (Z j)) p C x y|) ≤
      tailMass D H Z u v := by
  let s := univ.filter (fun i => Quotient.mk p i = C)
  have hs : s.card ≤ D := (card_le_univ s).trans
    ((single_le_sum (f := fun j => Fintype.card (B j))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hD)
  refine ⟨H^s.card, one_le_pow₀ hH, ?_⟩
  have hn (j : J) (i : B j) : 0 ≤ mean u v (fun x y => tail D H (Z j i x y)) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hu.1 x) (hv.1 y)) (tail_nonneg _ _ _)
  calc
    _ ≤ mean u v (fun x y => ∑ i ∈ s, tail D H (Z j i x y)) :=
      mean_mono hu hv fun x y => truncate_product s (fun i => Z j i x y) hs hH
    _ = ∑ i ∈ s, mean u v (fun x y => tail D H (Z j i x y)) := by
      simp only [mean, mul_sum]
      conv_lhs =>
        arg 2
        ext
        rw [sum_comm]
      rw [sum_comm]
    _ ≤ ∑ i, mean u v (fun x y => tail D H (Z j i x y)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hn j i)
    _ ≤ _ := single_le_sum (f := fun j => ∑ i, mean u v (fun x y => tail D H (Z j i x y)))
      (fun j _ => sum_nonneg fun i _ => hn j i) (mem_univ j)

theorem normalized_cut {w : A → ℝ} {u : A → X → ℝ} (hu : ∀ a, law (u a))
    {Z : ∀ j, B j → X → X → ℝ} {D : ℕ} (hD : (∑ j, Fintype.card (B j)) ≤ D)
    {H δ τ : ℝ} (hH : 1 ≤ H)
    (hE : pair w (fun a b => tailMass D H Z (u a) (u b)) ≤ τ)
    (j : J) (p : Setoid (B j)) (C : Quotient p)
    (hd : LocalCut w u (monomial (Z j) p C) δ) :
    LocalCut w u (monomial (bounded H (Z j)) p C) (δ + 2 * τ) := by
  obtain ⟨d,hd,havg⟩ := hd
  refine ⟨fun a b => d a b + 2 * tailMass D H Z (u a) (u b), ?_, ?_⟩
  · intro a b
    obtain ⟨c,hc,he⟩ := monomial_error (hu a) (hu b) Z hD hH j p C
    exact cut_perturb (hu a) (hu b) hc (hd a b) he
  rw [pair_add_scale]
  exact add_le_add havg (mul_le_mul_of_nonneg_left hE (by norm_num))

theorem three_errors {a b c d H τ : ℝ} (hH : 0 ≤ H)
    (ha : |a - H * c| ≤ τ) (hb : |b - H * d| ≤ τ) :
    |a - b| ≤ 2 * τ + H * |c - d| := by
  have h := abs_sub_le a (H * c) b
  have k := abs_sub_le (H * c) (H * d) b
  rw [← mul_sub, abs_mul, abs_of_nonneg hH, abs_sub_comm (H * d)] at k
  linarith only [ha,hb,h,k]

/-- Full counting transfer from averaged local cuts and marginal tails
to the exact `Counts` predicate needed by the cumulant comparison. -/
theorem counts_of_cuts {w : A → ℝ} {u : A → X → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hu : ∀ a, law (u a)) {Z : ∀ j, B j → X → X → ℝ}
    {D : ℕ} (hD : (∑ j, Fintype.card (B j)) ≤ D)
    {H δ τ : ℝ} (hH : 1 ≤ H) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hE : pair w (fun a b => tailMass D H Z (u a) (u b)) ≤ τ)
    (hc : ∀ j (p : Setoid (B j)) C, LocalCut w u (monomial (Z j) p C) δ) :
    Counts w u Z (2 * τ + H^D * (4 * D * (δ + 2 * τ))) := by
  let N := ∑ j, Fintype.card (B j)
  let Z' := fun j => bounded H (Z j)
  have hpos : 0 ≤ H := by linarith
  have hc' : Counts w u Z' (4 * N * (δ + 2 * τ)) := by
    unfold N
    rw [Nat.cast_sum]
    exact bounded_counts hw hu (fun j i x y => normed_abs hH _)
      (by positivity) (fun j p C => normalized_cut hu hD hH hE j p C (hc j p C))
  intro p q
  let E := fun a b => tailMass D H Z (u a) (u b)
  let diff := fun a b => |(∏ j, blockMoment (Z' j) (u a) (u b) (p j ⊓ q j)) -
      ∏ j, graphTerm (Z' j) (u a) (u b) (p j) (q j)|
  have hpoint (a b : A) :
      |(∏ j, blockMoment (Z j) (u a) (u b) (p j ⊓ q j)) -
       ∏ j, graphTerm (Z j) (u a) (u b) (p j) (q j)| ≤ 2 * E a b + H^N * diff a b := by
    unfold diff
    apply three_errors (by positivity)
    · simp_rw [diagonal_graph]
      exact truncate_graphs (hu a) (hu b) Z _ _ hD hH
    exact truncate_graphs (hu a) (hu b) Z p q hD hH
  apply (pair_mono hw hpoint).trans
  rw [pair_add_scale]
  have hscale : pair w (fun a b => 2 * E a b) = 2 * pair w E := by
    simp only [pair, mul_sum, mul_left_comm]
  rw [hscale]
  apply add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
  apply (mul_le_mul_of_nonneg_left (hc' p q) (by positivity : 0 ≤ H^N)).trans
  exact mul_le_mul (pow_le_pow_right₀ hH hD)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hD)
      (by norm_num)) (by positivity)) (by positivity) (by positivity)

end Unbounded

section Constants

/-- A single exponential moment pays for a discarded product, even if
all its occurrences are maximally correlated. We use the 32D-th term
of the exponential series. -/
theorem pointwise_tail {r D : ℕ} (hr : 2 ≤ r) (hDr : D ≤ r^4) (z : ℝ) :
    tail D ((r : ℝ)^100) z ≤ Real.exp (|z| / (r : ℝ)^34) / (r : ℝ)^(1100 * D) := by
  let R : ℝ := r
  have hR : 2 ≤ R := by unfold R; exact_mod_cast hr
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  change tail D (R^100) z ≤ Real.exp (|z| / R^34) / R^(1100 * D)
  unfold tail
  split_ifs with hz
  · let m := 32 * D
    have hm : (m : ℝ) ≤ R^9 := by
      have h32 : 32 ≤ R^5 := by
        exact (show (32 : ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
      have hD : (D : ℝ) ≤ R^4 := by unfold R; exact_mod_cast hDr
      calc
        _ = 32 * (D : ℝ) := by simp [m]
        _ ≤ R^5 * R^4 := mul_le_mul h32 hD (by positivity) (by positivity)
        _ = R^9 := (pow_add R 5 4).symm
    have hf : (Nat.factorial m : ℝ) ≤ R^(9*m) := by
      rw [pow_mul]
      exact (show (Nat.factorial m : ℝ) ≤ (m : ℝ)^m by exact_mod_cast Nat.factorial_le_pow m).trans (pow_le_pow_left₀ (by positivity) hm m)
    have h := Real.pow_div_factorial_le_exp (|z| / R^34) (by positivity) m
    rw [div_pow, div_div, ← pow_mul, div_le_iff₀ (by positivity)] at h
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (show 0 < R^(34*m) * (Nat.factorial m : ℝ) by positivity)
    refine le_trans ?_ h
    calc
      _ ≤ |z|^D * R^(1100*D) * (R^(34*m) * R^(9*m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)
      _ = |z|^D * R^(1100*D + (34*m + 9*m)) := by rw [mul_assoc, pow_add, pow_add]
      _ ≤ |z|^D * R^(100*(31*D)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by unfold m; omega)) (by positivity)
      _ ≤ |z|^D * |z|^(31*D) := by
        rw [pow_mul R 100]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz.le _) (by positivity)
      _ = |z|^m := by rw [← pow_add, show D + 31*D = m by unfold m; omega]
  positivity

theorem cost_budget {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4) :
    let R : ℝ := r
    let δ := 1 / R^(1000*D)
    2 * δ + (R^100)^D * (4 * D * (δ + 2 * δ)) ≤ 1 / R^(500*D) := by
  intro R δ
  have hR : 2 ≤ R := by unfold R; exact_mod_cast hr
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hD' : (D : ℝ) ≤ R^4 := by unfold R; exact_mod_cast hDr
  have hsmall : 2 + R^(100*D) * (12 * D) ≤ R^(500*D) := by
    have h14 : 14 ≤ R^4 := (show (14:ℝ) ≤ 2^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hR _)
    have hh := one_le_pow₀ h1 (n := 100*D)
    calc
      _ ≤ 14 * R^(100*D) * R^4 := by
        have he := mul_le_mul_of_nonneg_left hD' (show 0 ≤ R^(100*D) by positivity)
        have he' := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ h1 (n := 4))
        linarith only [he, he']
      _ ≤ R^4 * R^(100*D) * R^4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h14 (by positivity)) (by positivity)
      _ ≤ R^(500*D) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ h1 (by omega)
  calc
    _ = (2 + R^(100*D) * (12 * D)) * δ := by rw [pow_mul R 100]; ring
    _ ≤ R^(500*D) * δ := mul_le_mul_of_nonneg_right hsmall (by unfold δ; positivity)
    _ = _ := by
      unfold δ
      rw [show 1000 * D = 500 * D + 500 * D by omega, pow_add]
      field_simp

variable {J A X : Type*} [Fintype J] [Fintype A] [Fintype X]
  {B : J → Type*} [∀ j, Fintype (B j)]

/-- The cell mixture recovers the original law in each argument. -/
theorem mixture (w : A → ℝ) (u : A → X → ℝ) (μ : X → ℝ)
    (hm : ∀ x, (∑ a, w a * u a x) = μ x) (F : X → X → ℝ) :
    pair w (fun a b => mean (u a) (u b) F) = pair μ F := by
  let f := fun (z : A × A) (t : X × X) =>
    w z.1 * w z.2 * (u z.1 t.1 * u z.2 t.2 * F t.1 t.2)
  have he : (∑ z, ∑ t, f z t) = ∑ t, ∑ z, f z t := sum_comm
  simp only [f, Fintype.sum_prod_type] at he
  simp only [pair, mean, mul_sum]
  rw [he]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← hm x, ← hm y, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  ring

theorem tail_budget {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hs : (∑ j, Fintype.card (B j)) ≤ D)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {w : A → ℝ} {u : A → X → ℝ} (hm : ∀ x, (∑ a, w a * u a x) = μ x)
    {Z : ∀ j, B j → X → X → ℝ}
    (hexp : ∀ j i, pair μ (fun x y =>
      Real.exp (|Z j i x y| / (r : ℝ)^34)) ≤ (r : ℝ)^6) :
    pair w (fun a b => tailMass D ((r : ℝ)^100) Z (u a) (u b)) ≤
      1 / (r : ℝ)^(1000 * D) := by
  let R : ℝ := r
  have hR : 1 ≤ R := by unfold R; exact_mod_cast (show 1 ≤ r by omega)
  have hp : 0 < R := by linarith
  have hcoord (j : J) (i : B j) :
      pair w (fun a b => mean (u a) (u b) (fun x y => tail D (R^100) (Z j i x y))) ≤
        R^6 / R^(1100 * D) := by
    rw [mixture w u μ hm]
    apply (pair_mono hμ (fun x y => pointwise_tail hr hDr (Z j i x y))).trans
    have h := div_le_div_of_nonneg_right (hexp j i) (by positivity : 0 ≤ R^(1100 * D))
    simpa only [pair, sum_div, mul_div_assoc] using h
  have hh := pair_sum_le w _ _ fun j =>
    pair_sum_le w _ (fun _ : B j => R^6 / R^(1100 * D)) (hcoord j)
  apply hh.trans
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum]
  have hs' : ((∑ j, Fintype.card (B j) : ℕ) : ℝ) ≤ R^4 := by
    unfold R
    exact_mod_cast hs.trans hDr
  apply (mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ R^6 / R^(1100*D))).trans
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  change R^4 * R^6 * R^(1000*D) ≤ R^(1100*D)
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ hR (by omega)

/-- From local cut estimates for the raw monomials to the required counting
bound for all paired partitions. There is no boundedness assumption on Z. -/
theorem counting_from_partition {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hs : (∑ j, Fintype.card (B j)) ≤ D)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {w : A → ℝ} {u : A → X → ℝ} (hw : ∀ a, 0 ≤ w a) (hu : ∀ a, law (u a))
    (hm : ∀ x, (∑ a, w a * u a x) = μ x) {Z : ∀ j, B j → X → X → ℝ}
    (hexp : ∀ j i, pair μ (fun x y =>
      Real.exp (|Z j i x y| / (r : ℝ)^34)) ≤ (r : ℝ)^6)
    (hc : ∀ j (p : Setoid (B j)) C,
      LocalCut w u (monomial (Z j) p C) (1 / (r : ℝ)^(1000 * D))) :
    Counts w u Z (1 / (r : ℝ)^(500 * D)) := by
  have hE := tail_budget hr hD hDr hs hμ hm hexp
  have hR : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  intro p q
  exact (counts_of_cuts hw hu hs (one_le_pow₀ hR) (by positivity) (by positivity)
    hE hc p q).trans (cost_budget hr hD hDr)

/-- The counting estimate and the Möbius transfer together give the
averaged lower bound for any product of conditional joint cumulants. -/
theorem cumulants_from_partition {K : Type*} [Fintype K] {r D : ℕ}
    (hr : 2 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hs : (∑ j, Fintype.card (B j)) ≤ D)
    {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {w : A → ℝ} {u : A → X → ℝ} (hw : ∀ a, 0 ≤ w a) (hu : ∀ a, law (u a))
    (hm : ∀ x, (∑ a, w a * u a x) = μ x)
    (V : ∀ j, B j → X → K → ℝ)
    (hexp : ∀ j i, pair μ (fun x y =>
      Real.exp (|gram (V j) i x y| / (r : ℝ)^34)) ≤ (r : ℝ)^6)
    (hc : ∀ j (p : Setoid (B j)) C,
      LocalCut w u (monomial (gram (V j)) p C) (1 / (r : ℝ)^(1000 * D))) :
    -(1 / (r : ℝ)^(100 * D)) ≤
      pair w (fun a b => ∏ j, joint (gram (V j)) (u a) (u b)) :=
  joint_product_bound w hw u V (by omega) hD hDr hs
    (counting_from_partition hr hD hDr hs hμ hw hu hm hexp hc)

end Constants

end MR.Spectral
end
end

/-! # Truncation -/
section
/-!
# Second moments of monomials before and after conditioning

Use the 2D-th term of the exponential series on the part above a common
threshold. Below that threshold all factors can be bounded at once.
-/

noncomputable section
namespace MR.Truncation
open Finset MR.Spectral
open scoped Classical

variable {I X : Type*} [Fintype X] {S : Finset I} {Z : I → X → X → ℝ}
  {ν : X → ℝ} {r D Q : ℕ}

theorem scalar_power (hr : 100 ≤ r) (hDr : D ≤ r^4) (z : ℝ) :
    |z|^(2*D) ≤ (r : ℝ)^(80*D) * Real.exp (|z| / (2 * (r : ℝ)^34)) := by
  let R : ℝ := r
  have hR : 2 ≤ R := by unfold R; exact_mod_cast (show 2 ≤ r by omega)
  have h1 : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hD : (D : ℝ) ≤ R^4 := by unfold R; exact_mod_cast hDr
  let n := 2*D
  have hn : (n : ℝ) ≤ R^5 := by
    calc
      _ = 2 * (D : ℝ) := by simp [n]
      _ ≤ R * R^4 := mul_le_mul hR hD (by positivity) (by positivity)
      _ = _ := (pow_succ' R 4).symm
  have hfac : (Nat.factorial n : ℝ) ≤ R^(5*n) := by
    rw [pow_mul]
    exact (show (Nat.factorial n : ℝ) ≤ (n : ℝ)^n by exact_mod_cast Nat.factorial_le_pow n).trans
      (pow_le_pow_left₀ (by positivity) hn n)
  have hbase : 2 * R^34 ≤ R^35 := by
    rw [pow_succ' R 34]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  have h := Real.pow_div_factorial_le_exp (|z| / (2 * R^34)) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  rw [mul_comm ((r : ℝ)^(80*D))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase n) hfac
    (by positivity) (by positivity)).trans
  rw [← pow_mul, ← pow_add, show 35*n + 5*n = 80*D by unfold n; omega]

/-- On the large-value event the spare half of the exponential
compensates for conditioning on two cells of mass at least exp(-q). -/
theorem shifted_tail (hr : 100 ≤ r) (hDr : D ≤ r^4) {q H : ℝ} (hq : 0 ≤ q)
    (hH : (4 * (r : ℝ)^34 * q)^2 ≤ H) (z : ℝ) :
    tail D H (z^2) ≤ (r : ℝ)^(80*D) * Real.exp (-2*q) *
      Real.exp (|z| / (r : ℝ)^34) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold tail
  split_ifs with hz
  · have hs : 4 * (r : ℝ)^34 * q ≤ |z| := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [sq_abs]
      rw [abs_of_nonneg (sq_nonneg _)] at hz
      exact hH.trans hz.le
    have he : |z| / (2 * (r : ℝ)^34) ≤ -2*q + |z| / (r : ℝ)^34 := by
      field_simp
      linarith
    rw [abs_pow, ← pow_mul, mul_assoc, ← Real.exp_add]
    exact (scalar_power hr hDr z).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
  positivity

theorem product_envelope (hS : S.card ≤ D) {H : ℝ} (hH : 1 ≤ H) (z : I → ℝ) :
    (∏ i ∈ S, z i)^2 ≤ H^D + ∑ i ∈ S, tail D H (z i ^ 2) := by
  have ht := le_of_abs_le (truncate_product S (fun i => z i ^ 2) hS hH)
  have hp : H^S.card * (∏ i ∈ S, normed H (z i ^ 2)) ≤ H^D := by
    have hh := le_of_abs_le (MR.Cumulants.abs_product_bound
      (fun i => normed H (z i ^ 2)) (fun i => normed_abs hH _) S)
    exact (mul_le_of_le_one_right (by positivity) hh).trans (pow_le_pow_right₀ hH hS)
  rw [← prod_pow]
  exact (sub_le_iff_le_add'.mp ht).trans (add_le_add hp le_rfl)

theorem tail_average (hr : 100 ≤ r) (hDr : D ≤ r^4) {q H : ℝ} (hq : 0 ≤ q)
    (hH : (4 * (r : ℝ)^34 * q)^2 ≤ H) (hν : law ν) (F : X → X → ℝ)
    (he : mean ν ν (fun x y => Real.exp (|F x y| / (r : ℝ)^34)) ≤
      Real.exp (2*q) * (r : ℝ)^6) :
    mean ν ν (fun x y => tail D H (F x y ^ 2)) ≤ (r : ℝ)^(80*D) * (r : ℝ)^6 := by
  apply (mean_mono hν hν (fun x y => shifted_tail hr hDr hq hH (F x y))).trans
  let c := (r : ℝ)^(80*D) * Real.exp (-2*q)
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ c by unfold c; positivity)
  have hh : c * (Real.exp (2*q) * (r : ℝ)^6) = (r : ℝ)^(80*D) * (r : ℝ)^6 := by
    unfold c
    rw [← mul_assoc, mul_assoc _ (Real.exp (-2*q)) (Real.exp (2*q)), ← Real.exp_add,
      show -2*q + 2*q = 0 by ring, Real.exp_zero, mul_one]
  rw [hh] at h
  simpa only [c, mean, mul_sum, mul_left_comm] using h

theorem common_energy (hr : 100 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hS : S.card ≤ D) (hν : law ν) {q H : ℝ} (hq : 0 ≤ q)
    (hH : 1 ≤ H) (hbig : (4 * (r : ℝ)^34 * q)^2 ≤ H)
    (hmean : ∀ i ∈ S, mean ν ν (fun x y => Real.exp (|Z i x y| / (r : ℝ)^34)) ≤
      Real.exp (2*q) * (r : ℝ)^6) :
    mean ν ν (fun x y => (∏ i ∈ S, Z i x y)^2) ≤ H^D + (r : ℝ)^(90*D) := by
  have hR : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  apply (mean_mono hν hν (fun x y => product_envelope hS hH (fun i => Z i x y))).trans
  have hsum : mean ν ν (fun x y => H^D + ∑ i ∈ S, tail D H (Z i x y ^ 2)) =
      H^D + ∑ i ∈ S, mean ν ν (fun x y => tail D H (Z i x y ^ 2)) := by
    simp only [mean, mul_add, sum_add_distrib]
    congr 1
    · simp only [← sum_mul, ← mul_sum, hν.2, one_mul, mul_one]
    simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext
      rw [sum_comm]
    rw [sum_comm]
  rw [hsum]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ S, (r : ℝ)^(80*D) * (r : ℝ)^6 :=
      sum_le_sum fun i hi => tail_average hr hDr hq hbig hν _ (hmean i hi)
    _ ≤ (r : ℝ)^4 * ((r : ℝ)^(80*D) * (r : ℝ)^6) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS.trans hDr) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hR (by omega)

/-- Global energy per monomial, including the empty product. -/
theorem global_energy (hr : 100 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hS : S.card ≤ D) (hν : law ν)
    (hmean : ∀ i ∈ S, mean ν ν (fun x y => Real.exp (|Z i x y| / (r : ℝ)^34)) ≤
      (r : ℝ)^6) :
    mean ν ν (fun x y => (∏ i ∈ S, Z i x y)^2) ≤ (r : ℝ)^(100*D) := by
  have hR : 2 ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
  have h1 : 1 ≤ (r : ℝ) := by linarith
  refine (common_energy (Z := Z) hr hD hDr hS hν (q := 0) (H := 1)
    le_rfl le_rfl (by simp) (by simpa using hmean)).trans ?_
  rw [one_pow]
  calc
    _ ≤ (r : ℝ)^(90*D) + (r : ℝ)^(90*D) := add_le_add (one_le_pow₀ h1) le_rfl
    _ ≤ (r : ℝ) * (r : ℝ)^(90*D) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h1 (by omega)

/-- Bound on a large cell, where the allowed cost of conditioning on
both endpoints is exp(2Q). Its right hand side is U², U = Q^(2D). -/
theorem local_energy (hr : 100 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hQ : r^(1000*D) ≤ Q) (hS : S.card ≤ D) (hν : law ν)
    (hmean : ∀ i ∈ S, mean ν ν (fun x y => Real.exp (|Z i x y| / (r : ℝ)^34)) ≤
      Real.exp (2*(Q : ℝ)) * (r : ℝ)^6) :
    mean ν ν (fun x y => (∏ i ∈ S, Z i x y)^2) ≤ ((Q : ℝ)^(2*D))^2 := by
  have hR : 100 ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 ≤ (r : ℝ) := by linarith
  have hQR : (r : ℝ)^(1000*D) ≤ Q := by exact_mod_cast hQ
  have hpow (n : ℕ) (hn : n ≤ 1000*D) : (r : ℝ)^n ≤ Q :=
    (pow_le_pow_right₀ h1 hn).trans hQR
  have hQ2 : 2 ≤ (Q : ℝ) := by
    have h := hpow 1 (by omega)
    rw [pow_one] at h
    linarith
  have hQ1 : 1 ≤ (Q : ℝ) := by linarith
  have hbase : (4 * (r : ℝ)^34 * Q)^2 ≤ (Q : ℝ)^3 := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_succ' (Q : ℝ) 2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (r : ℝ) * (r : ℝ)^(34*2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact hpow _ (by omega)
  apply (common_energy hr hD hDr hS hν (by positivity) (one_le_pow₀ hQ1) hbase hmean).trans
  have he : (r : ℝ)^(90*D) ≤ ((Q : ℝ)^3)^D := by
    rw [← pow_mul]
    have h := pow_le_pow_right₀ hQ1 (show 1 ≤ 3*D by omega)
    rw [pow_one] at h
    exact (hpow _ (by omega)).trans h
  calc
    _ ≤ 2 * ((Q : ℝ)^3)^D := by rw [two_mul]; exact add_le_add le_rfl he
    _ ≤ (Q : ℝ) * ((Q : ℝ)^3)^D := mul_le_mul_of_nonneg_right hQ2 (by positivity)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ hQ1 (by omega)

end MR.Truncation
end
end

/-! # Mixed -/
section
/-!
# Conditional products for one finite partition

The sample indices of all cumulants use the same two cells. The monomial
tests index positions rather than distinct colours, so repetitions are kept
when several occurrences form a single edge in the counting argument.
-/

noncomputable section
namespace MR.Mixed
open Finset
open scoped Classical

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r D K : ℕ} {lam : ℝ}
  {w : Ω → ℝ} {π : Ω → C} {Z : Fin r → Ω → Ω → ℝ}

/-- All ordered lists, including the empty list. -/
abbrev Tests (r D : ℕ) := Σ d : Fin (D+1), Fin d.val → Fin r

def test (Z : Fin r → Ω → Ω → ℝ) (j : Tests r D) (x y : Ω) :=
  ∏ i, Z (j.2 i) x y

theorem card_tests (hr : 2 ≤ r) (D : ℕ) : Fintype.card (Tests r D) ≤ r^(D+1) := by
  have hn (n : ℕ) : ∑ i ∈ range n, r^i ≤ r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      exact (add_le_add ih le_rfl).trans
        (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hr)
  simp only [Tests, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => r^i)]
  exact hn _

def Cuts (w : Ω → ℝ) (π : Ω → C) (Z : Fin r → Ω → Ω → ℝ) (D : ℕ) : Prop :=
  ∀ j : Tests r D, Spectral.LocalCut (Cells.weight w π) (Cells.cond w π)
    (test Z j) (1 / (r : ℝ)^(1000*D))

/-- A class of zero mass contributes zero even though its conditional
law is defined by a fallback choice. -/
theorem mixture (hw : Selection.Law w) (π : Ω → C) (x : Ω) :
    ∑ a, Cells.weight w π a * Cells.cond w π a x = w x := by
  simp [Cells.weighted_cond hw]

omit [Fintype Ω] in
/-- Embed each colour's feature space in its own summand of a common
finite direct sum. Empty feature spaces require no special case. -/
theorem common_gram (hg : Selection.Gram Z) :
    ∃ (E : Type) (_ : Fintype E) (V : Fin r → Ω → E → ℝ), Cumulants.gram V = Z := by
  choose n U hU using hg
  let E := Σ i : Fin r, Fin (n i)
  let V := fun (i : Fin r) (x : Ω) (e : E) => if e.1 = i then U e.1 x e.2 else 0
  refine ⟨E, inferInstance, V, ?_⟩
  funext i x y
  unfold Cumulants.gram Cumulants.dot E
  rw [Fintype.sum_sigma, sum_eq_single i]
  · simpa only [V, ite_true] using (hU i x y).symm
  · intro j _ hji
    simp [V, hji]
  · simp

/-- Reindex precisely those positions in a block, without simplifying
any coincidences between values of the colour assignment. -/
theorem Cuts.block (hc : Cuts w π Z D) {d : ℕ} (hd : d ≤ D) (f : Fin d → Fin r)
    (p : Setoid (Fin d)) (B : Quotient p) :
    Spectral.LocalCut (Cells.weight w π) (Cells.cond w π)
      (Spectral.monomial (fun i => Z (f i)) p B) (1 / (r : ℝ)^(1000*D)) := by
  let s := univ.filter fun i => Quotient.mk p i = B
  have hs : s.card ≤ D := (card_le_univ s).trans (by simpa using hd)
  let j : Tests r D := ⟨⟨s.card, Nat.lt_succ_of_le hs⟩, fun i => f (s.equivFin.symm i)⟩
  have he : Spectral.monomial (fun i => Z (f i)) p B = test Z j := by
    funext x y
    change (∏ i ∈ s, Z (f i) x y) = _
    rw [← prod_coe_sort]
    exact (Equiv.prod_comp s.equivFin.symm (fun i : s => Z (f i) x y)).symm
  rw [he]
  exact hc j

/-- Mixed conditional cumulants averaged over the same two independently
drawn cells. The degree budget is the sum of all tuple lengths. -/
theorem lower (hr : 2 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z)
    (hc : Cuts w π Z D) {J : Type*} [Fintype J] {d : J → ℕ} (hs : (∑ j, d j) ≤ D)
    (f : ∀ j, Fin (d j) → Fin r) :
    -(1 / (r : ℝ)^(100 * D)) ≤ Cumulants.pair (Cells.weight w π) (fun a b =>
      ∏ j, Cumulants.joint (fun i => Z (f j i)) (Cells.cond w π a) (Cells.cond w π b)) := by
  obtain ⟨E, hE, U, hU⟩ := common_gram hz.gram
  let V := fun (j : J) (i : Fin (d j)) => U (f j i)
  have hv (j : J) : Cumulants.gram (V j) = fun i => Z (f j i) := by
    funext i
    exact congrFun hU (f j i)
  have hs' : (∑ j, Fintype.card (Fin (d j))) ≤ D := by simpa using hs
  have hl := Spectral.cumulants_from_partition hr hD hDr hs' hw.1
    (Cells.law_weight hw π).1 (fun a => Cells.law_cond hw π a) (mixture hw π) V
    (by intro j i; rw [hv]; exact hz.marginal (f j i))
    (by
      intro j p B
      rw [hv]
      have hd : d j ≤ D :=
        (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hs
      exact hc.block hd (f j) p B)
  simpa only [hv] using hl

/-- Each test defines a symmetric positive semidefinite kernel, including
the constant kernel corresponding to the empty tuple. -/
theorem positive (hg : Selection.Gram Z) (j : Tests r D) :
    (∀ x y, test Z j x y = test Z j y x) ∧
    ∀ a : Ω → ℝ, 0 ≤ ∑ x, ∑ y, a x * a y * test Z j x y := by
  refine ⟨?_, fun a => Selection.mixed_nonnegative hg a j.2⟩
  intro x y
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨_, _, h⟩ := hg (j.2 i)
  rw [h, h]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem global_energy (hr : 100 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z) (j : Tests r D) :
    ∑ x, ∑ y, w x * w y * test Z j x y ^ 2 ≤ (r : ℝ)^(100*D) := by
  have hs : (univ : Finset (Fin j.1.val)).card ≤ D := by
    simpa using Nat.le_of_lt_succ j.1.isLt
  exact Truncation.global_energy (Z := fun i => Z (j.2 i)) hr hD hDr hs hw
    (fun i _ => hz.marginal (j.2 i))

omit [Fintype C] in
/-- Conditioning on two endpoints in a cell of mass at least exp(-Q)
costs at most a factor of exp(2Q) in any nonnegative expectation. -/
theorem conditional_bound (hw : Selection.Law w) {Q : ℕ} {i : C}
    (hi : Real.exp (-(Q : ℝ)) ≤ Cells.weight w π i)
    (F : Ω → Ω → ℝ) (hf : ∀ x y, 0 ≤ F x y) :
    Spectral.mean (Cells.cond w π i) (Cells.cond w π i) F ≤
      Real.exp (2 * (Q : ℝ)) * Selection.pairMean w F := by
  let p := Cells.weight w π i
  let ν := Cells.cond w π i
  have hν (x : Ω) : 0 ≤ ν x := (Cells.law_cond hw π i).1 x
  have hc (x : Ω) : ν x ≤ Real.exp (Q : ℝ) * w x := by
    have hp : p * ν x ≤ w x := by
      unfold p ν
      rw [Cells.weighted_cond hw]
      split
      · exact le_rfl
      · exact hw.1 x
    have h := (mul_le_mul_of_nonneg_right hi (hν x)).trans hp
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
    exact h
  rw [two_mul, Real.exp_add]
  unfold Spectral.mean Selection.pairMean
  simp only [mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul (hc x) (hc y) (hν y) (mul_nonneg (Real.exp_pos _).le (hw.1 x))) (hf x y)
  simpa only [ν, mul_comm, mul_left_comm, mul_assoc] using h

theorem local_energy (hr : 100 ≤ r) (hD : 1 ≤ D) (hDr : D ≤ r^4)
    (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z)
    (Q : ℕ) (hQ : r^(1000*D) ≤ Q) (C : Type) [Fintype C] (π : Ω → C)
    (i : C) (hi : Real.exp (-(Q : ℝ)) ≤ Cells.weight w π i) (j : Tests r D) :
    ∑ x, ∑ y, Cells.cond w π i x * Cells.cond w π i y * test Z j x y ^ 2 ≤
      ((Q : ℝ)^(2*D))^2 := by
  have hs : (univ : Finset (Fin j.1.val)).card ≤ D := by
    simpa using Nat.le_of_lt_succ j.1.isLt
  apply Truncation.local_energy (Z := fun k => Z (j.2 k)) hr hD hDr hQ hs
    (Cells.law_cond hw π i)
  intro k _
  exact (conditional_bound hw hi _ (fun _ _ => (Real.exp_pos _).le)).trans
    (mul_le_mul_of_nonneg_left (hz.marginal (j.2 k)) (Real.exp_pos _).le)

end MR.Mixed
end
end

/-! # Even -/
section
/-! Unconditional even moments for the selection argument. -/

noncomputable section
namespace MR.Selection
open Real Finset

variable {Ω : Type} [Fintype Ω] {r K j : ℕ} {lam : ℝ}
  {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {J : Finset (Fin r)}

namespace Pair

theorem mono (hw : Law w) {f g : Ω → Ω → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    pairMean w f ≤ pairMean w g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hw.1 x) (hw.1 y))

theorem const (hw : Law w) (a : ℝ) : pairMean w (fun _ _ => a) = a := by
  simp [pairMean, ← sum_mul, ← mul_sum, hw.2]

theorem add {f g : Ω → Ω → ℝ} :
    pairMean w (fun x y => f x y + g x y) = pairMean w f + pairMean w g := by
  simp [pairMean, mul_add, sum_add_distrib]

theorem mul {f : Ω → Ω → ℝ} {a : ℝ} :
    pairMean w (fun x y => a * f x y) = a * pairMean w f := by
  simp only [pairMean, mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem sum_type {ι : Type*} [Fintype ι] {f : ι → Ω → Ω → ℝ} :
    pairMean w (fun x y => ∑ i, f i x y) = ∑ i, pairMean w (f i) := by
  simp only [pairMean, mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

end Pair

/-- Positivity of every power of a sum over a set of coordinates. -/
theorem sum_power_nonnegative (hg : Gram Z) (w : Ω → ℝ) (J : Finset (Fin r)) (n : ℕ) :
    0 ≤ pairMean w (fun x y => (∑ i ∈ J, Z i x y)^n) := by
  classical
  have he (x y) : (∑ i ∈ J, Z i x y)^n =
      ∑ c : Fin n → ↥J, ∏ k, Z (c k) x y := by
    rw [← Fintype.prod_sum (fun _ : Fin n => fun i : ↥J => Z i x y)]
    simp only [prod_const, card_univ, Fintype.card_fin, sum_coe_sort J (fun i => Z i x y)]
  simp_rw [he]
  rw [Pair.sum_type]
  exact sum_nonneg fun c _ => mixed_nonnegative hg w (fun k => (c k).val)

/-- Uniform slack in the moment order, with D equal to the ceiling of 4L. -/
theorem order_slack (hr : (100 : ℝ) ≤ r) (hl : 1 ≤ lam)
    (ht : lam * r ≤ (r:ℝ)^2) :
    (⌈4 * L r lam⌉₊ : ℝ) + 1 ≤ (r:ℝ)^10 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h0 : 0 ≤ lam := by linarith
  have hlr : lam ≤ r := by
    apply le_of_mul_le_mul_right _ hr0
    rwa [← sq]
  have hL : 4 * L r lam ≤ 4000 * (r:ℝ)^5 := by
    calc
      _ ≤ 4 * (1000 * (r:ℝ)^2 * (r:ℝ)^3) := by unfold L; gcongr
      _ = _ := by ring
  have h5 : (4002:ℝ) ≤ (r:ℝ)^5 :=
    (show (4002 : ℝ) ≤ 100^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hr 5)
  have hc := Nat.ceil_lt_add_one (by unfold L; positivity : 0 ≤ 4 * L r lam)
  have hh := mul_le_mul_of_nonneg_right h5 (by positivity : (0:ℝ) ≤ (r:ℝ)^5)
  linarith

/-- Beyond the truncation we can pay for the whole polynomial directly
with one marginal exponential. This avoids Cauchy-Schwarz on the bad set. -/
theorem tail_power {R U : ℝ} {n : ℕ} (hr : 100 ≤ R) (hu : R^100 ≤ U)
    (hn : (n : ℝ) ≤ R^10) :
    (R^3 * U)^n ≤ (R^7)⁻¹ * exp (U/R^34) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hu0 : 0 < U := lt_of_lt_of_le (by positivity) hu
  obtain ⟨y, hye⟩ : ∃ y, y = U/R^100 := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := by rw [hye]; exact (one_le_div (by positivity)).mpr hu
  have hy : 0 < y := zero_lt_one.trans_le hy1
  have hmul : U = R^100 * y := by rw [hye]; field_simp
  have hyR : R ≤ R*y := le_mul_of_one_le_right hr0.le hy1
  have hRy : y ≤ R*y := le_mul_of_one_le_left hy.le hr1
  have hl : log (R^3 * U) ≤ 104 * (R*y) := by
    rw [hmul, log_mul (by positivity) (by positivity),
        log_mul (by positivity) hy.ne', log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    linarith [log_le_sub_one_of_pos hr0, log_le_sub_one_of_pos hy]
  have hq : (n:ℝ) * log (R^3 * U) ≤ 104 * (R^11*y) := by
    calc
      _ ≤ R^10 * (104 * (R*y)) := mul_le_mul_of_nonneg_left hl (by positivity)
        |>.trans (mul_le_mul_of_nonneg_right hn (by positivity))
      _ = _ := by ring
  have h7 : log R ≤ R^11*y := (log_le_sub_one_of_pos hr0).trans
    (by linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 (by decide : 11 ≠ 0)) hy.le])
  have h55 : 111 ≤ R^55 :=
    (show (111:ℝ) ≤ 100^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hr 2).trans (pow_le_pow_right₀ hr1 (by decide)))
  have hpay : 111 * (R^11*y) ≤ U/R^34 := by
    rw [hmul]
    calc
      _ ≤ R^55 * (R^11*y) := mul_le_mul_of_nonneg_right h55 (by positivity)
      _ = _ := by field_simp
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  linarith

set_option maxRecDepth 4096 in
theorem positive_tail_or_clip {T : ℝ} {n : ℕ}
    (hr : (100:ℝ) ≤ r) (hT : 0 ≤ T) (ht : T ≤ (r:ℝ)^2) (hn : (n:ℝ) ≤ (r:ℝ)^10)
    (z : Fin r → ℝ) (J : Finset (Fin r)) :
    max (T * ∑ i ∈ J, z i) 0 ^ n ≤
      ((n.factorial : ℝ) / 2^n) * exp (2 * T * ∑ i ∈ J, clipped r (z i)) +
      ((r:ℝ)^7)⁻¹ * ∑ i, exp (|z i|/(r:ℝ)^34) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hc (i : Fin r) : 0 ≤ clipped r (z i) :=
    le_min (le_max_right _ _) (by positivity)
  have hsum : 0 ≤ ∑ i ∈ J, clipped r (z i) := sum_nonneg (fun i _ => hc i)
  by_cases h : ∀ i, |z i| ≤ (r:ℝ)^100
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hu : max (T * ∑ i ∈ J, z i) 0 ≤ T * ∑ i ∈ J, clipped r (z i) := by
      apply max_le _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hT
      exact sum_le_sum fun i _ => le_min (le_max_left _ _) ((le_abs_self _).trans (h i))
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
    have he := pow_div_factorial_le_exp (2*T*∑ i ∈ J, clipped r (z i)) (by positivity) n
    rw [mul_assoc, mul_pow, div_le_iff₀ hfac] at he
    apply le_trans (pow_le_pow_left₀ (le_max_right _ _) hu n)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_assoc]
    linarith only [he]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => |z i|) ⟨i, mem_univ _⟩
    have hbig : (r:ℝ)^100 ≤ |z k| := hi.le.trans (hk i (mem_univ _))
    have hsum' : ∑ i ∈ J, z i ≤ r * |z k| := by
      have hcard : (J.card : ℝ) ≤ r := by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin r)
      calc
        _ ≤ ∑ _ ∈ J, |z k| := sum_le_sum fun i _ => (le_abs_self _).trans (hk i (mem_univ _))
        _ = J.card * |z k| := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
    have hu : max (T * ∑ i ∈ J, z i) 0 ≤ (r:ℝ)^3 * |z k| := by
      apply max_le _ (by positivity)
      calc
        _ ≤ T * (r * |z k|) := mul_le_mul_of_nonneg_left hsum' hT
        _ ≤ (r:ℝ)^2 * (r * |z k|) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by ring
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (pow_le_pow_left₀ (le_max_right _ _) hu n).trans
      ((tail_power hr hbig hn).trans (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun i => exp (|z i|/(r:ℝ)^34))
          (fun _ _ => (exp_pos _).le) (mem_univ k)) (by positivity)))

theorem positive_unconditional {n : ℕ} (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r:ℝ)^2)
    (hJ : J.card = 1 ∨ J = univ) (hn : (n:ℝ) ≤ (r:ℝ)^10) :
    pairMean w (fun x y => max (lam * r * ∑ i ∈ J, Z i x y) 0 ^ n) ≤
      ((n.factorial : ℝ) / 2^n) * exp (L r lam * J.card / r) + 1 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have h := Pair.mono hw (fun x y => positive_tail_or_clip hr (by positivity) ht hn
    (fun i => Z i x y) J)
  rw [Pair.add, Pair.mul, Pair.mul, Pair.sum_type] at h
  apply h.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (H.exponential J hJ) (by positivity)
  · rw [← div_eq_inv_mul, div_le_one (by positivity)]
    calc
      _ ≤ ∑ _i : Fin r, (r:ℝ)^6 := sum_le_sum fun i _ => H.marginal i
      _ = _ := by simp; ring

theorem even_successor (u : ℝ) (hj : Even j) :
    u^j + u^(j+1) ≤ 1 + 2 * max u 0 ^ (j+1) := by
  have hp : |u|^j ≤ 1 + |u|^(j+1) := by
    rcases le_total |u| 1 with hu | hu
    · exact (pow_le_one₀ (abs_nonneg _) hu).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ hu (by omega : j ≤ j+1)).trans
        (le_add_of_nonneg_left zero_le_one)
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu] at hp
    rw [max_eq_left hu]
    linarith
  · rw [abs_of_nonpos hu, pow_succ, hj.neg_pow] at hp
    rw [max_eq_right hu, zero_pow (by omega : j+1 ≠ 0), pow_succ]
    linarith

theorem factorial_payment {c : ℝ} (hc : 1 ≤ c) (j : ℕ) :
    1 + 2 * (((j+1).factorial : ℝ) / 2^(j+1) * c + 1) ≤
      (10*c) * j.factorial := by
  have hjf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hj : (j:ℝ) + 1 ≤ 2^j := by exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  have hf : ((j+1).factorial : ℝ) / 2^(j+1) ≤ (j.factorial : ℝ) / 2 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α := ℝ) j.factorial)]
  linarith [mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ c),
    one_le_mul_of_one_le_of_one_le hc hjf]

/-- Section 3, even moments before conditioning. Only the singleton or
full-set exponential estimate and the unconditional Gram law are used. -/
theorem even_moment (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r:ℝ)^2)
    (hJ : J.card = 1 ∨ J = univ) (hj : Even j) (hd : j ≤ ⌈4 * L r lam⌉₊) :
    (lam * r)^j / (j.factorial : ℝ) * pairMean w (fun x y => (∑ i ∈ J, Z i x y)^j) ≤
      10 * exp (L r lam * J.card / r) := by
  have hl0 : 0 ≤ lam := by linarith
  have hn : ((j+1 : ℕ):ℝ) ≤ (r:ℝ)^10 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left (Nat.cast_le.mpr hd) 1).trans (order_slack hr hl ht)
  let U := fun x y => lam * r * ∑ i ∈ J, Z i x y
  have h := Pair.mono hw (fun x y => even_successor (U x y) hj)
  rw [Pair.add, Pair.add, Pair.const hw, Pair.mul] at h
  have hm (n : ℕ) : pairMean w (fun x y => U x y ^ n) =
      (lam * r)^n * pairMean w (fun x y => (∑ i ∈ J, Z i x y)^n) := by
    simp only [U, mul_pow, Pair.mul]
  have hodd : 0 ≤ pairMean w (fun x y => U x y ^ (j+1)) := by
    rw [hm]
    exact mul_nonneg (by positivity) (sum_power_nonnegative H.gram w J _)
  have hjf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [div_mul_eq_mul_div, div_le_iff₀ hjf, ← hm]
  apply le_trans _ (factorial_payment (one_le_exp (by unfold L; positivity)) j)
  refine (le_add_of_nonneg_right hodd).trans (h.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (positive_unconditional hw H hr hl ht hJ hn) (by norm_num))

theorem shifted_power {x a : ℝ} {n : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hn : 0 < n) :
    (x / (a+n))^n ≤ a / (a+n) + ((n:ℝ)/(a+n)) * (exp (-a) * exp x) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < a+n := by positivity
  let u := max (x-a) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow : (u/n)^n ≤ exp (-a) * exp x := by
    rw [← exp_add, add_comm, ← sub_eq_add_neg, div_pow]
    rcases le_total x a with h | h
    · unfold u
      rw [max_eq_right (by linarith : x-a ≤ 0), zero_pow hn.ne', zero_div]
      exact (exp_pos _).le
    · unfold u
      rw [max_eq_left (sub_nonneg.mpr h)]
      refine le_trans ?_ (pow_div_factorial_le_exp _ (sub_nonneg.mpr h) n)
      exact div_le_div_of_nonneg_left (pow_nonneg (sub_nonneg.mpr h) _) hfac
        (by exact_mod_cast Nat.factorial_le_pow n)
  have hadd : a/(a+n) + (n:ℝ)/(a+n) = 1 := by rw [← add_div, div_self hR.ne']
  have hc := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1))
    (Set.mem_Ici.mpr (div_nonneg hu hn0.le)) (by positivity) (by positivity) hadd
  simp only [smul_eq_mul, mul_one, one_pow] at hc
  have hle : x/(a+n) ≤ a/(a+n) + (n:ℝ)/(a+n)*(u/n) := by
    rw [show (n:ℝ)/(a+n)*(u/n) = u/(a+n) by field_simp, ← add_div]
    exact div_le_div_of_nonneg_right (by unfold u; linarith [le_max_left (x-a) 0]) hR.le
  exact (pow_le_pow_left₀ (by positivity) hle n).trans
    (hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by positivity))))

theorem exponential_power (hw : Law w) {a : ℝ} (ha : 0 ≤ a) (hr0 : (0:ℝ) < r)
    (i : Fin r) {n : ℕ} (hn : 0 < n)
    (hex : pairMean w (fun x y => exp (|Z i x y| / (r:ℝ)^34)) ≤ exp a) :
    pairMean w (fun x y => |Z i x y|^n) ≤ ((r:ℝ)^34 * (a + n))^n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 < a+n := by positivity
  have he : exp (-a) * exp a = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hh := Pair.mono hw fun x y =>
    shifted_power (by positivity : 0 ≤ |Z i x y| / (r:ℝ)^34) ha hn
  rw [Pair.add, Pair.const hw, Pair.mul, Pair.mul] at hh
  have hu : pairMean w (fun x y => (|Z i x y| / (r:ℝ)^34 / (a+n))^n) ≤ 1 := by
    apply hh.trans
    have ht := (mul_le_mul_of_nonneg_left hex (exp_pos (-a)).le).trans_eq he
    have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)/(a+n))
    rw [mul_one] at h
    apply le_trans (add_le_add le_rfl h)
    rw [← add_div, div_self hR.ne']
  simp_rw [div_div, div_pow, div_eq_inv_mul, Pair.mul] at hu
  rw [← div_eq_inv_mul, div_le_one (by positivity)] at hu
  exact hu

/-- The marginal bound in the paper, in powered form for all positive
integer moments. -/
theorem marginal_power (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (1 : ℝ) ≤ r) (i : Fin r) {n : ℕ} (hn : 0 < n) :
    pairMean w (fun x y => |Z i x y|^n) ≤ ((r:ℝ)^34 * (6 * log r + n))^n := by
  have hr0 : (0:ℝ) < r := by linarith
  apply exponential_power hw (mul_nonneg (by norm_num) (log_nonneg hr)) hr0 i hn
  rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_natCast_mul, exp_log hr0]
  exact H.marginal i

theorem marginal_large (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r:ℝ)^2)
    (i : Fin r) {n : ℕ} (hn : 0 < n) (hd : n ≤ 2*⌈4 * L r lam⌉₊ + 2) :
    pairMean w (fun x y => |Z i x y|^n) ≤ ((r:ℝ)^50)^n := by
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hq : (n : ℝ) ≤ 2 * ((⌈4 * L r lam⌉₊:ℝ) + 1) := by
    have hd' : n ≤ 2 * (⌈4 * L r lam⌉₊ + 1) := by omega
    exact_mod_cast hd'
  have hsum : 6 * log (r:ℝ) + n ≤ 8 * (r:ℝ)^10 := by
    linarith [order_slack hr hl ht, log_le_sub_one_of_pos hr0,
      le_self_pow₀ hr1 (by decide : 10 ≠ 0)]
  have h8 : 8 ≤ (r:ℝ)^6 := by linarith [le_self_pow₀ hr1 (by decide : 6 ≠ 0)]
  apply le_trans (marginal_power hw H hr1 i hn)
  have hs := log_nonneg hr1
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (r:ℝ)^34 * ((r:ℝ)^6 * (r:ℝ)^10) := by
      exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right h8 (by positivity)))
        (by positivity)
    _ = _ := by ring

theorem product_square_mean {I : Type*} [Fintype I] (hd : 0 < Fintype.card I)
    (u : I → ℝ) :
    (∏ i, u i)^2 ≤ ((Fintype.card I : ℝ))⁻¹ * ∑ i, |u i|^(2*Fintype.card I) := by
  have hd0 : (0:ℝ) < Fintype.card I := by exact_mod_cast hd
  have h := geom_mean_le_arith_mean univ (fun _ : I => 1)
    (fun i => |u i|^(2*Fintype.card I)) (fun _ _ => zero_le_one)
    (by simpa using hd0) (fun _ _ => by positivity)
  simp only [rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one,
    pow_mul, sq_abs, prod_pow] at h
  rw [← div_eq_inv_mul]
  simpa only [pow_mul, sq_abs, prod_pow, Real.pow_rpow_inv_natCast (sq_nonneg (∏ i, u i)) hd.ne'] using h

/-- Second moment of every monomial used as a partition test. -/
theorem monomial_second (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r:ℝ)^2)
    {I : Type*} [Fintype I] (c : I → Fin r)
    (hd : 0 < Fintype.card I) (hu : Fintype.card I ≤ ⌈4 * L r lam⌉₊) :
    pairMean w (fun x y => (∏ i, Z (c i) x y)^2) ≤ (r:ℝ)^(100*Fintype.card I) := by
  have hd0 : (0:ℝ) < Fintype.card I := by exact_mod_cast hd
  have h := Pair.mono hw (fun x y => product_square_mean hd (fun i => Z (c i) x y))
  rw [Pair.mul, Pair.sum_type] at h
  apply h.trans
  calc
    _ ≤ ((Fintype.card I : ℝ))⁻¹ * ∑ _ : I, ((r:ℝ)^50)^(2*Fintype.card I) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        marginal_large hw H hr hl ht (c i) (by omega) (by omega)) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hd0.ne', ← pow_mul]
      congr 1
      omega

/-- Restriction to a cell of mass at least exp(-Q) increases a pair
expectation of a nonnegative function by at most exp(2Q). -/
theorem conditional_exponential (hw : Law w) (H : Hypotheses K lam w Z)
    {u : Ω → ℝ} (hu : Law u) {Q : ℝ} (hc : ∀ x, u x ≤ exp Q * w x)
    (hr : (0 : ℝ) < r) (i : Fin r) :
    pairMean u (fun x y => exp (|Z i x y| / (r:ℝ)^34)) ≤ exp (2*Q + 6*log r) := by
  rw [exp_add, show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_natCast_mul, exp_log hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.marginal i) (exp_pos _).le)
  rw [two_mul, exp_add, ← Pair.mul]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have h := mul_le_mul (hc x) (hc y) (hu.1 y) (mul_nonneg (exp_pos _).le (hw.1 x))
  rw [mul_mul_mul_comm] at h
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq (by ring)

theorem conditional_tail (hw : Law w) (H : Hypotheses K lam w Z)
    {u : Ω → ℝ} (hu : Law u) {Q : ℝ} (hc : ∀ x, u x ≤ exp Q * w x)
    (hr : (0 : ℝ) < r) (i : Fin r) (v : ℝ) :
    pairMean u (fun x y =>
      if (r:ℝ)^34 * (2*Q + 6*log r + v) < |Z i x y| then 1 else 0) ≤ exp (-v) := by
  let a := 2*Q + 6*log r
  apply le_of_mul_le_mul_left _ (exp_pos (a + v))
  rw [← Pair.mul, ← exp_add, add_neg_cancel_right]
  apply le_trans _ (conditional_exponential hw H hu hc hr i)
  apply Pair.mono hu
  intro x y
  split
  · rename_i h
    rw [mul_one, exp_le_exp, le_div_iff₀ (by positivity), mul_comm]
    exact h.le
  · rw [mul_zero]
    exact (exp_pos _).le

theorem conditional_monomial (hw : Law w) (H : Hypotheses K lam w Z)
    {u : Ω → ℝ} (hu : Law u) {Q : ℝ} (hc : ∀ x, u x ≤ exp Q * w x)
    (hr : (100:ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r:ℝ)^2)
    (hQ : (r:ℝ)^1000 ≤ Q)
    {I : Type*} [Fintype I] (c : I → Fin r)
    (hd : 0 < Fintype.card I) (hd' : Fintype.card I ≤ ⌈4 * L r lam⌉₊) :
    pairMean u (fun x y => (∏ i, Z (c i) x y)^2) ≤ Q^(4*Fintype.card I) := by
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hg : 0 ≤ log (r:ℝ) := log_nonneg hr1
  have hd0 : (0:ℝ) < Fintype.card I := by exact_mod_cast hd
  have hdr : (Fintype.card I : ℝ) ≤ Q := by
    have hh : (Fintype.card I : ℝ) ≤ (r:ℝ)^10 :=
      (Nat.cast_le.mpr hd').trans (le_trans (le_add_of_nonneg_right zero_le_one)
        (order_slack hr hl ht))
    exact (hh.trans (pow_le_pow_right₀ hr1 (by decide : 10 ≤ 1000))).trans hQ
  have hlog : log (r:ℝ) ≤ Q :=
    (log_le_sub_one_of_pos hr0).trans ((sub_le_self _ zero_le_one).trans
      ((le_self_pow₀ hr1 (by decide : 1000 ≠ 0)).trans hQ))
  have hscale : 10 * (r:ℝ)^34 ≤ Q := by
    calc
      _ ≤ (r:ℝ) * (r:ℝ)^34 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (r:ℝ)^35 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hr1 (by decide : 35 ≤ 1000)).trans hQ
  have hbound (i : I) : pairMean u (fun x y => |Z (c i) x y|^(2*Fintype.card I)) ≤
      Q^(4*Fintype.card I) := by
    apply le_trans (exponential_power hu (by positivity) hr0 (c i) (by omega)
      (conditional_exponential hw H hu hc hr0 (c i)))
    rw [show 4*Fintype.card I = 2*(2*Fintype.card I) by omega, pow_mul Q]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    calc
      _ ≤ (r:ℝ)^34 * (10 * Q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hscale hQ0.le]
  have h := Pair.mono hu (fun x y => product_square_mean hd (fun i => Z (c i) x y))
  rw [Pair.mul, Pair.sum_type] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => hbound i)
    (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hd0.ne']

end MR.Selection
end
end

/-! # Cross -/
section
/-! Signed moments via the uncentred scalar cumulant recurrence. -/

noncomputable section
namespace MR.Cross
open Real Finset MR.Cumulants

variable {A : Type*} [Fintype A] {r d D n q : ℕ} {w : A → ℝ}
  {f : ∀ j : ℕ, (Fin j → Fin r) → A → A → ℝ}
  {c : ∀ j : ℕ, (Fin j → Fin r) → ℝ}
  {R : ℕ → A → A → ℝ} {T L ε : ℝ} {H : A → A → ℝ}

def term (c : ∀ j : ℕ, (Fin j → Fin r) → ℝ)
    (f : ∀ j : ℕ, (Fin j → Fin r) → A → A → ℝ)
    (j : ℕ) (a b : A) := ∑ I, c j I * f j I a b

/-- H is the product already extracted from the recurrence. This bound
also allows replacing a factor by a nonnegative linear combination. -/
def Guard (w : A → ℝ) (f : ∀ j : ℕ, (Fin j → Fin r) → A → A → ℝ)
    (H : A → A → ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ k : ℕ, ∀ e : Fin k → ℕ, (∀ j, 0 < e j) → (∑ j, e j) ≤ n →
    ∀ p : ∀ j, Fin (e j) → Fin r, -ε ≤ pair w (fun a b => H a b * ∏ j, f (e j) (p j) a b)

theorem Guard.empty (h : Guard w f H n ε) : -ε ≤ pair w H := by
  simpa using h 0 (fun _ => 0) (fun j => j.elim0) (by simp) (fun j => j.elim0)

theorem Guard.extend (h : Guard w f H n ε) (hq : 0 < q) (hqn : q ≤ n)
    (I : Fin q → Fin r) :
    Guard w f (fun a b => H a b * f q I a b) (n-q) ε := by
  intro k e he hs p
  let E : Fin (k+1) → ℕ := Fin.cons q e
  let P : ∀ j, Fin (E j) → Fin r :=
    Fin.cons (α := fun j => Fin (E j) → Fin r) I p
  have hE (j : Fin (k+1)) : 0 < E j := by
    cases j using Fin.cases with
    | zero => exact hq
    | succ i => exact he i
  have hsum : ∑ j, E j ≤ n := by
    rw [Fin.sum_univ_succ]
    change q + ∑ j, e j ≤ n
    omega
  have hp := h (k+1) E hE hsum P
  simp only [Fin.prod_univ_succ, ← mul_assoc] at hp
  exact hp

theorem coeff_sum (hcb : ∀ j I, c j I ≤ T^j) (q : ℕ) :
    ∑ I, c q I ≤ ((r:ℝ)*T)^q := by
  calc
    _ ≤ ∑ _I : Fin q → Fin r, T^q := sum_le_sum fun I _ => hcb q I
    _ = _ := by simp [mul_pow]

theorem Guard.step (h : Guard w f H n ε) (he : 0 ≤ ε)
    (hc : ∀ j I, 0 ≤ c j I) (hcb : ∀ j I, c j I ≤ T^j) (hq : 0 < q) (hqn : q ≤ n) :
    Guard w f (fun a b => H a b * term c f q a b) (n-q) (ε * (r*T)^q) := by
  intro k e he' hs p
  have h' (I : Fin q → Fin r) := (h.extend hq hqn I) k e he' hs p
  let F : (Fin q → Fin r) → A → A → ℝ := fun I a b =>
    H a b * f q I a b * ∏ j, f (e j) (p j) a b
  have hid (a b) : H a b * term c f q a b * ∏ j, f (e j) (p j) a b =
      ∑ I, c q I * F I a b := by
    rw [term, mul_sum, sum_mul]
    apply sum_congr rfl
    intro I _
    unfold F
    ring
  simp_rw [hid]
  rw [pair_sum]
  calc
    _ ≤ -(ε * (∑ I, c q I)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left (coeff_sum hcb q) he)
    _ = ∑ I, c q I * (-ε) := by rw [← sum_mul]; ring
    _ ≤ _ := sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h' I) (hc q I)

structure Recurrence (D : ℕ) (T : ℝ) (c : ∀ j : ℕ, (Fin j → Fin r) → ℝ)
    (f : ∀ j : ℕ, (Fin j → Fin r) → A → A → ℝ) (R : ℕ → A → A → ℝ) : Prop where
  Tnonneg : 0 ≤ T
  positive : ∀ j I, 0 ≤ c j I
  bound : ∀ j I, c j I ≤ T^j
  base : ∀ a b, R 0 a b = 1
  recurs : ∀ n : ℕ, n < D → ∀ a b, ((n:ℝ)+1) * R (n+1) a b =
    ∑ j ∈ range (n+1), ((j:ℝ)+1) * (∑ I, c (j+1) I * f (j+1) I a b) * R (n-j) a b

def branch (w : A → ℝ) (H : A → A → ℝ) (c : ∀ j : ℕ, (Fin j → Fin r) → ℝ)
    (f : ∀ j : ℕ, (Fin j → Fin r) → A → A → ℝ) (R : ℕ → A → A → ℝ)
    (n j : ℕ) :=
  ((j+1 : ℕ):ℝ) * pair w (fun a b => H a b * term c f (j+1) a b * R (n-(j+1)) a b)

theorem mean_step (rec : Recurrence D T c f R) (hn : 0 < n) (hD : n ≤ D) :
    (n:ℝ) * pair w (fun a b => H a b * R n a b) =
      ∑ j ∈ range n, branch w H c f R n j := by
  cases n with
  | zero => omega
  | succ n =>
    have h (a b) : ((n+1:ℕ):ℝ) * (H a b * R (n+1) a b) =
        ∑ j ∈ range (n+1), ((j+1:ℕ):ℝ) *
          (H a b * term c f (j+1) a b * R (n+1-(j+1)) a b) := by
      rw [Nat.cast_add, Nat.cast_one, mul_left_comm, rec.recurs n hD, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, term]
      ring
    simp only [branch, pair, mul_sum]
    rw [sum_comm (s := range (n+1))]
    apply sum_congr rfl
    intro a _
    rw [sum_comm (s := range (n+1))]
    apply sum_congr rfl
    intro b _
    rw [mul_left_comm, h, mul_sum]
    exact sum_congr rfl (fun j _ => mul_left_comm _ _ _)

theorem error_step {U : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hq : q ≤ n) :
    q * (ε * U^q * (2*U)^(n-q)) ≤ ε * (2*U)^n := by
  have h2 : (q:ℝ) ≤ 2^q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  calc
    _ ≤ 2^q * (ε * U^q * (2*U)^(n-q)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ε * ((2*U)^q * (2*U)^(n-q)) := by rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hq]

theorem branch_bound (rec : Recurrence D T c f R) (h : Guard w f H n ε) (he : 0 ≤ ε)
    {j : ℕ} (hj : j ∈ range n)
    (ih : ∀ k < n, ∀ {H : A → A → ℝ} {ε : ℝ}, Guard w f H k ε → 0 ≤ ε →
      -(ε * (2*(r*T))^k) ≤ pair w (fun a b => H a b * R k a b)) :
    0 ≤ branch w H c f R n j + ε * (2*(r*T))^n := by
  have ht := rec.Tnonneg
  have hq : j+1 ≤ n := mem_range.mp hj
  have hstep := h.step he rec.positive rec.bound (show 0 < j+1 by omega) hq
  have hsub := ih (n-(j+1)) (by omega) hstep (by positivity)
  have hb := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (α := ℝ) (j+1))
  unfold branch
  linarith only [hb, error_step (by positivity : (0:ℝ) ≤ r*T) he hq]

/-- A bound on all terms, including the recursions with a fixed prefix.
Each of the n possible first orders costs at most ε(2rT)^n before
division by n. -/
theorem all_lower (rec : Recurrence D T c f R) (hD : n ≤ D)
    (h : Guard w f H n ε) (he : 0 ≤ ε) :
    -(ε * (2*(r*T))^n) ≤ pair w (fun a b => H a b * R n a b) := by
  induction n using Nat.strong_induction_on generalizing H ε with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst n
      simpa only [pow_zero, mul_one, rec.base] using h.empty
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    have hb : 0 ≤ ∑ j ∈ range n, (branch w H c f R n j + ε * (2*(r*T))^n) := by
      apply sum_nonneg
      intro j hj
      exact branch_bound rec h he hj (fun k hk {_ _} => ih k hk (hk.le.trans hD))
    rw [sum_add_distrib, ← mean_step rec hn hD, sum_const, card_range, nsmul_eq_mul] at hb
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hb]

theorem distinguished_step (rec : Recurrence D T c f R) (hD : n ≤ D)
    (h : Guard w f H n ε) (he : 0 ≤ ε) (hd : 0 < d) (hdn : d ≤ n) :
    d * (pair w (fun a b => H a b * term c f d a b * R (n-d) a b) +
      ε * (r*T)^d * (2*(r*T))^(n-d)) ≤
    n * (pair w (fun a b => H a b * R n a b) + ε * (2*(r*T))^n) := by
  have hn : 0 < n := by omega
  have ht := rec.Tnonneg
  have hb (j) (hj : j ∈ range n) : 0 ≤ branch w H c f R n j + ε * (2*(r*T))^n :=
    branch_bound rec h he hj (fun _ hk {_ _} => all_lower rec (hk.le.trans hD))
  have hsum := single_le_sum hb (mem_range.mpr (by omega : d-1 < n))
  rw [sum_add_distrib, ← mean_step rec hn hD, sum_const, card_range, nsmul_eq_mul,
    branch, Nat.sub_add_cancel hd] at hsum
  rw [mul_add, mul_add]
  exact (add_le_add le_rfl (error_step (by positivity) he hdn)).trans hsum

/-- Follow the branch of size d exactly ℓ times. Its successive multipliers
are 1/ℓ, 1/(ℓ-1), ..., 1, hence the factorial denominator. -/
theorem equal_lower (rec : Recurrence D T c f R) {ℓ : ℕ} (hd : 0 < d)
    (hD : ℓ*d ≤ D) (h : Guard w f H (ℓ*d) ε) (he : 0 ≤ ε) :
    1 / (ℓ.factorial : ℝ) * pair w (fun a b => H a b * term c f d a b ^ ℓ) ≤
    pair w (fun a b => H a b * R (ℓ*d) a b) + ε * (2*(r*T))^(ℓ*d) := by
  induction ℓ generalizing H ε with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero, mul_one,
      Nat.zero_mul, rec.base]
    exact le_add_of_nonneg_right he
  | succ ℓ ih =>
    have ht := rec.Tnonneg
    have hdn : d ≤ (ℓ+1)*d := by rw [Nat.succ_mul]; omega
    have hn : (ℓ+1)*d - d = ℓ*d := by rw [Nat.succ_mul]; omega
    have hstep := h.step he rec.positive rec.bound hd hdn
    rw [hn] at hstep
    have hsub := ih (by omega) hstep (by positivity)
    have hs := distinguished_step rec hD h he hd hdn
    rw [hn] at hs
    have hlead := (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (α := ℝ) d)).trans hs
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    have hk : (0:ℝ) < (ℓ+1:ℕ) := by positivity
    apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.mul_pos (Nat.succ_pos ℓ) hd :
      (0:ℝ) < (↑((ℓ+1)*d) : ℝ))
    refine le_trans (le_of_eq ?_) hlead
    have hid (a b) : H a b * term c f d a b ^ (ℓ+1) =
        H a b * term c f d a b * term c f d a b ^ ℓ := by rw [pow_succ', ← mul_assoc]
    have hf : (0:ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
    simp only [hid, Nat.factorial_succ, Nat.cast_mul]
    field_simp

theorem error_budget {ℓ : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D) (hord : ℓ*d ≤ D)
    (hT : 0 ≤ T) (ht : T ≤ (r:ℝ)^2)
    (hc : ∀ j I, 0 ≤ c j I) (hcb : ∀ j I, c j I ≤ T^j) :
    let δ := 1 / (r:ℝ)^(100*D)
    δ * (2*(r*T))^(ℓ*d) +
      (1 / (ℓ.factorial:ℝ)) * ((∑ I, c d I)^ℓ * (2*δ)) ≤ 1 := by
  intro δ
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hr0 : (0:ℝ) < r := by linarith
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hb : (2*(r*T))^(ℓ*d) ≤ (r:ℝ)^(4*D) := by
    have hb1 : 2 * (r*T) ≤ (r:ℝ)^4 := by
      calc
        _ ≤ (r:ℝ) * (r*(r:ℝ)^2) := by gcongr
        _ = _ := by ring
    exact (pow_le_pow_left₀ (by positivity) hb1 _).trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hr1 (by omega))
  have hf : 1 / (ℓ.factorial:ℝ) ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (by exact_mod_cast (show 1 ≤ ℓ.factorial from Nat.factorial_pos ℓ)) |>.trans (by norm_num)
  have hc' : (∑ I, c d I)^ℓ ≤ (r:ℝ)^(4*D) := by
    apply le_trans _ hb
    calc
      _ ≤ ((r*T)^d)^ℓ :=
        pow_le_pow_left₀ (sum_nonneg fun I _ => hc d I) (coeff_sum hcb d) _
      _ = (r*T)^(ℓ*d) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [mul_nonneg hr0.le hT]) _
  calc
    _ ≤ δ*(r:ℝ)^(4*D) + 1*((r:ℝ)^(4*D)*(2*δ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb hδ)
        (mul_le_mul hf (mul_le_mul_of_nonneg_right hc' (by positivity))
          (mul_nonneg (pow_nonneg (sum_nonneg fun I _ => hc d I) _) (by positivity))
          zero_le_one)
    _ = (3 * (r:ℝ)^(4*D)) / (r:ℝ)^(100*D) := by unfold δ; ring
    _ ≤ _ := by
      rw [div_le_one (by positivity)]
      calc
        _ ≤ (r:ℝ)^2 * (r:ℝ)^(4*D) := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hr1 (by omega)

/-- The signed moment estimate of §4. The scalar recurrence retains the
first-order term. No centring or pointwise positivity of cumulants is needed. -/
theorem of_recurrence (hr : 2 ≤ r) (hD : 1 ≤ D) (hd : 0 < d)
    (hord : Norms.order L d * d ≤ D) (hT : 0 ≤ T) (ht : T ≤ (r:ℝ)^2)
    (hc : ∀ j I, 0 ≤ c j I) (hcb : ∀ j I, c j I ≤ T^j)
    (h0 : ∀ a b, R 0 a b = 1)
    (hrec : ∀ n : ℕ, n < D → ∀ a b, ((n:ℝ)+1) * R (n+1) a b =
      ∑ j ∈ range (n+1), ((j:ℝ)+1) * (∑ I, c (j+1) I * f (j+1) I a b) * R (n-j) a b)
    (hprod : ∀ k : ℕ, ∀ e : Fin k → ℕ, (∀ j, 0 < e j) → (∑ j, e j) ≤ D →
      ∀ p : ∀ j, Fin (e j) → Fin r,
        -(1/(r:ℝ)^(100*D)) ≤ pair w (fun a b => ∏ j, f (e j) (p j) a b))
    (hm : pair w (R (Norms.order L d*d)) ≤ 10*exp L)
    (θ : (Fin d → Fin r) → ℝ) (hθ : ∀ I, |θ I| ≤ 1) :
    Norms.Cross w L d (fun a b => ∑ I, c d I * θ I * f d I a b) := by
  let ℓ := Norms.order L d
  let δ := 1/(r:ℝ)^(100*D)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hR : Recurrence D T c f R := ⟨hT, hc, hcb, h0, hrec⟩
  have hguard : Guard w f (fun _ _ => 1) (ℓ*d) δ := by
    intro k e he hs p
    simp only [one_mul]
    exact hprod k e he (hs.trans hord) p
  have hmain := equal_lower hR hd hord hguard hδ
  simp only [one_mul, term] at hmain
  have hprod' (p : Fin ℓ → (Fin d → Fin r)) :
      -δ ≤ pair w (fun a b => ∏ j, f d (p j) a b) :=
    hprod ℓ (fun _ => d) (fun _ => hd) (by simpa using hord) p
  have hsign := signed_power w ℓ (f d) (c d) θ (hc d) hθ hδ hprod'
  have herr := error_budget hr hD hord hT ht hc hcb
  unfold Norms.Cross
  apply le_trans (mul_le_mul_of_nonneg_left hsign (by positivity : (0:ℝ) ≤ 1/ℓ.factorial))
  rw [mul_add]
  dsimp only [ℓ, δ] at *
  linarith only [hmain, hm, herr]

end MR.Cross
end
end

/-! # Recurrence -/
section
/-!
# The scalar moment–cumulant recurrence from set partitions

Fix a distinguished position. In the convolution of the moments with the
cumulants, a nonempty set of positions carrying the moment is a marked block
that misses that position. A partition into k blocks can therefore occur
in k − 1 marked ways and one unmarked way. The Möbius coefficients cancel
for k > 1. Only the one-block partition survives.
-/
noncomputable section
namespace MR.Recurrence
open Finset MR.Cumulants
open scoped Classical MR.Cumulants

variable {I J : Type*} [Fintype I]

def fiber (p : Setoid I) (c : Quotient p) : Finset I :=
  univ.filter (fun i => Quotient.mk p i = c)

def blocks (M : ℕ → ℝ) (p : Setoid I) : ℝ :=
  ∏ c : Quotient p, M (fiber p c).card

def κ (M : ℕ → ℝ) (n : ℕ) : ℝ := ∑ p : Setoid (Fin n), coeff p * blocks M p

def IsBlock (p : Setoid I) (B : Finset I) : Prop := ∃ c, fiber p c = B

@[simp] lemma mem_fiber {p : Setoid I} {c : Quotient p} {i : I} :
    i ∈ fiber p c ↔ Quotient.mk p i = c := by simp [fiber]

lemma out_mem (p : Setoid I) (c : Quotient p) :
    c.out ∈ fiber p c := mem_fiber.mpr c.out_eq

lemma fiber_injective (p : Setoid I) : Function.Injective (fiber p) := by
  intro x y h
  have hx := out_mem p x
  rw [h] at hx
  exact x.out_eq.symm.trans (mem_fiber.mp hx)

section Restriction

variable {B : Finset I}

def emb (e : J ≃ ↥Bᶜ) (j : J) : I := (e j).val

lemma emb_notMem (e : J ≃ ↥Bᶜ) (j : J) : emb e j ∉ B :=
  mem_compl.mp (e j).property

lemma emb_surj (e : J ≃ ↥Bᶜ) {i : I} (hi : i ∉ B) : ∃ j, emb e j = i := by
  refine ⟨e.symm ⟨i, mem_compl.mpr hi⟩, ?_⟩
  simp [emb]

/-- The relation of a marked partition on its complement determines the partition. -/
lemma pull_inj (e : J ≃ ↥Bᶜ) {p q : Setoid I}
    (hp : IsBlock p B) (hq : IsBlock q B)
    (he : Setoid.comap (emb e) p = Setoid.comap (emb e) q) : p = q := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  have hcp (i : I) : i ∈ B ↔ Quotient.mk p i = c := by rw [← hc, mem_fiber]
  have hdq (i : I) : i ∈ B ↔ Quotient.mk q i = d := by rw [← hd, mem_fiber]
  apply Setoid.ext
  intro x y
  by_cases hx : x ∈ B
  · rw [← Quotient.eq, ← Quotient.eq, (hcp x).mp hx, (hdq x).mp hx]
    simpa only [eq_comm] using (hcp y).symm.trans (hdq y)
  by_cases hy : y ∈ B
  · rw [← Quotient.eq, ← Quotient.eq, (hcp y).mp hy, (hdq y).mp hy]
    exact (hcp x).symm.trans (hdq x)
  obtain ⟨j, rfl⟩ := emb_surj e hx
  obtain ⟨k, rfl⟩ := emb_surj e hy
  rw [← Setoid.comap_rel, he, Setoid.comap_rel]

/-- Conversely each partition of the complement extends by adding B as a block. -/
lemma pull_surj (e : J ≃ ↥Bᶜ) (hB : B.Nonempty) (q : Setoid J) :
    ∃ p : Setoid I, IsBlock p B ∧ Setoid.comap (emb e) p = q := by
  let f : I → Option (Quotient q) := fun i =>
    if h : i ∈ B then none else some (Quotient.mk q (e.symm ⟨i, mem_compl.mpr h⟩))
  obtain ⟨x, hx⟩ := hB
  refine ⟨Setoid.ker f, ⟨Quotient.mk _ x, ?_⟩, ?_⟩
  · ext i
    rw [mem_fiber, Quotient.eq, Setoid.ker_def]
    by_cases hi : i ∈ B <;> simp [f, hx, hi]
  · have hf (j : J) : f (emb e j) = some (Quotient.mk q j) := by
      rw [show f (emb e j) = _ from dite_eq_right (emb_notMem e j)]
      simp [emb]
    apply Setoid.ext
    intro i j
    rw [Setoid.comap_rel, Setoid.ker_def, hf, hf, Option.some.injEq, Quotient.eq]

variable [Fintype J]

/-- Passing from the restricted partition to the original one omits exactly
the marked block, and preserves all other block sizes. -/
lemma pull_blocks (M : ℕ → ℝ) (e : J ≃ ↥Bᶜ) (p : Setoid I) (hp : IsBlock p B) :
    Fintype.card (Quotient (Setoid.comap (emb e) p)) = Fintype.card (Quotient p) - 1 ∧
      blocks M p = M B.card * blocks M (Setoid.comap (emb e) p) := by
  obtain ⟨c, hc⟩ := hp
  let q := Setoid.comap (emb e) p
  let g : Quotient q → Quotient p := Quotient.map (emb e) (fun _ _ h => h)
  have gm (j : J) : g (Quotient.mk q j) = Quotient.mk p (emb e j) := rfl
  have gi : Function.Injective g := by
    intro x y h
    obtain ⟨i, rfl⟩ := Quotient.exists_rep x
    obtain ⟨j, rfl⟩ := Quotient.exists_rep y
    rw [gm, gm, Quotient.eq] at h
    exact Quotient.eq.mpr h
  have im (x : Quotient q) (_ : x ∈ univ) : g x ∈ univ.erase c := by
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    obtain ⟨j, rfl⟩ := Quotient.exists_rep x
    rw [gm, ne_eq, ← mem_fiber, hc]
    exact emb_notMem e j
  have su (y : Quotient p) (hy : y ∈ univ.erase c) :
      ∃ x, ∃ _ : x ∈ univ, g x = y := by
    have ho : y.out ∉ B := by
      rw [← hc, mem_fiber, Quotient.out_eq]
      exact (mem_erase.mp hy).1
    obtain ⟨j, hj⟩ := emb_surj e ho
    exact ⟨Quotient.mk q j, mem_univ _, by rw [gm, hj, Quotient.out_eq]⟩
  have sz (x : Quotient q) : (fiber q x).card = (fiber p (g x)).card := by
    refine card_bij (fun j _ => emb e j) ?_ ?_ ?_
    · intro j hj
      rw [mem_fiber, ← gm, mem_fiber.mp hj]
    · exact fun i _ j _ h => e.injective (Subtype.ext h)
    · intro i hi
      have ho : i ∉ B := by
        rw [← hc, mem_fiber, mem_fiber.mp hi]
        exact (mem_erase.mp (im x (mem_univ x))).1
      obtain ⟨j, rfl⟩ := emb_surj e ho
      exact ⟨j, mem_fiber.mpr (gi (mem_fiber.mp hi)), rfl⟩
  constructor
  · have h := card_bij (fun x _ => g x) im (fun _ _ _ _ h => gi h) su
    rw [card_erase_of_mem (mem_univ c), card_univ, card_univ] at h
    exact h
  · unfold blocks
    rw [← mul_prod_erase _ _ (mem_univ c), hc]
    congr 1
    exact (prod_bij (fun x _ => g x) im (fun _ _ _ _ h => gi h) su
      (fun x _ => congrArg M (sz x))).symm

end Restriction

/-- Möbius weight of a partition with one block removed. -/
def marked (p : Setoid I) : ℝ :=
  (-1 : ℝ) ^ (Fintype.card (Quotient p) - 2) *
    ↑(Nat.factorial (Fintype.card (Quotient p) - 2))

lemma marked_sum (M : ℕ → ℝ) (B : Finset I) (hB : B.Nonempty) :
    (∑ p : Setoid I with IsBlock p B, marked p * blocks M p) =
      M B.card * κ M (Fintype.card I - B.card) := by
  let e : Fin (Fintype.card I - B.card) ≃ ↥Bᶜ :=
    Fintype.equivOfCardEq (by simp)
  rw [κ, mul_sum]
  refine sum_bij (fun p _ => Setoid.comap (emb e) p) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · exact fun p hp q hq => pull_inj e (mem_filter.mp hp).2 (mem_filter.mp hq).2
  · intro q _
    obtain ⟨p, hp, he⟩ := pull_surj e hB q
    exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, he⟩
  · intro p hp
    obtain ⟨hc, hb⟩ := pull_blocks M e p (mem_filter.mp hp).2
    rw [hb, coeff_factorial, hc, Nat.sub_sub, marked]
    ring

def choices (i : I) : Finset (Finset I) := (univ.erase i).powerset.erase ∅

lemma marked_count (p : Setoid I) (i : I) :
    ((choices i).filter (IsBlock p)).card = Fintype.card (Quotient p) - 1 := by
  have h : ((choices i).filter (IsBlock p)) =
      (univ.erase (Quotient.mk p i)).image (fiber p) := by
    ext B
    constructor
    · intro hB
      obtain ⟨hb, c, rfl⟩ := mem_filter.mp hB
      refine mem_image.mpr ⟨c, mem_erase.mpr ⟨?_, mem_univ _⟩, rfl⟩
      intro hi
      have hs := mem_powerset.mp (mem_erase.mp hb).2
      exact (mem_erase.mp (hs (mem_fiber.mpr hi.symm))).1 rfl
    · intro hB
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hB
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_powerset.mpr ?_⟩, c, rfl⟩
      · exact Finset.ne_empty_iff_nonempty.mpr ⟨_, out_mem p c⟩
      · intro j hj
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rintro rfl
        exact (mem_erase.mp hc).1 (mem_fiber.mp hj).symm
  rw [h, card_image_of_injective _ (fiber_injective p),
    card_erase_of_mem (mem_univ _), card_univ]

lemma cancellation (p : Setoid I) (i : I) :
    coeff p + (((choices i).filter (IsBlock p)).card : ℝ) * marked p =
      if p = ⊤ then 1 else 0 := by
  rw [marked_count]
  by_cases hp : p = ⊤
  · have hle : Fintype.card (Quotient p) ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro a b
      rw [← Quotient.out_eq a, ← Quotient.out_eq b, Quotient.eq]
      exact Setoid.eq_top_iff.mp hp _ _
    rw [coeff_factorial, Nat.sub_eq_zero_of_le hle, ite_eq_left hp]
    simp
  · have hg : 1 < Fintype.card (Quotient p) := by
      obtain ⟨x, y, hxy⟩ : ∃ x y, ¬ p x y := by
        by_contra! h
        exact hp (Setoid.eq_top_iff.mpr h)
      exact Fintype.one_lt_card_iff.mpr
        ⟨Quotient.mk p x, Quotient.mk p y, fun h => hxy (Quotient.eq.mp h)⟩
    have h : Fintype.card (Quotient p) - 1 = Fintype.card (Quotient p) - 2 + 1 := by omega
    rw [ite_eq_right hp, coeff_factorial, h, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      marked]
    ring

lemma blocks_top (M : ℕ → ℝ) (i : I) : blocks M (⊤ : Setoid I) = M (Fintype.card I) := by
  let a := Quotient.mk (⊤ : Setoid I) i
  have he (j : I) : Quotient.mk (⊤ : Setoid I) j = a := Quotient.eq.mpr trivial
  have hf : fiber ⊤ a = univ := by ext x; simp [he]
  rw [blocks, prod_eq_single a, hf, card_univ]
  · intro b _ hb
    exact (hb (b.out_eq.symm.trans (he b.out))).elim
  · simp

lemma all_markings (M : ℕ → ℝ) (i : I) :
    (∑ p : Setoid I, coeff p * blocks M p) +
      (∑ B ∈ choices i, M B.card * κ M (Fintype.card I - B.card)) = M (Fintype.card I) := by
  have h (B : Finset I) (hb : B ∈ choices i) :
      M B.card * κ M (Fintype.card I - B.card) =
        ∑ p : Setoid I, if IsBlock p B then marked p * blocks M p else 0 := by
    rw [← sum_filter]
    exact (marked_sum M B (Finset.ne_empty_iff_nonempty.mp (mem_erase.mp hb).1)).symm
  rw [sum_congr rfl h, sum_comm (s := choices i), ← sum_add_distrib]
  calc
    _ = ∑ p : Setoid I, if p = ⊤ then blocks M p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← add_mul, cancellation]
      simp [ite_mul]
    _ = M (Fintype.card I) := by
      rw [Fintype.sum_ite_eq' ⊤ (blocks M), blocks_top M i]

/-- Distinguishing one label gives the usual unnormalised recurrence. -/
theorem raw_recurrence (M : ℕ → ℝ) (hM : M 0 = 1) (n : ℕ) :
    M (n+1) = ∑ i ∈ range (n+1), (n.choose i : ℝ) * M i * κ M (n-i+1) := by
  let s := (univ : Finset (Fin (n+1))).erase 0
  have hs : s.card = n := by simp [s]
  let g : ℕ → ℝ := fun i => M i * κ M (n+1-i)
  have hm : (∑ B ∈ s.powerset, g B.card) = M (n+1) := by
    rw [← add_sum_erase _ _ (show (∅ : Finset (Fin (n+1))) ∈ s.powerset by simp)]
    simp only [g, card_empty, hM, one_mul, Nat.sub_zero]
    have hz := all_markings M (0 : Fin (n+1))
    rw [Fintype.card_fin] at hz
    have ch : choices (0 : Fin (n+1)) = s.powerset.erase ∅ := by
      ext B
      simp only [choices, s, mem_erase, mem_powerset, subset_iff]
    rw [ch] at hz
    exact hz
  rw [← hm, sum_powerset_apply_card g, hs]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [nsmul_eq_mul, mul_assoc]
  simp only [g, show n+1-i = n-i+1 by omega]

/-- The convolution after dividing each coefficient by its factorial. -/
theorem recurrence (M : ℕ → ℝ) (hM : M 0 = 1) (n : ℕ) :
    ((n:ℝ)+1) * (M (n+1) / (n+1).factorial) =
      ∑ j ∈ range (n+1), ((j:ℝ)+1) * (κ M (j+1) / (j+1).factorial) *
        (M (n-j)/(n-j).factorial) := by
  rw [raw_recurrence M hM, ← sum_range_reflect, sum_div, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, Nat.cast_choose ℝ (Nat.sub_le n j),
    Nat.sub_sub_self h, Nat.factorial_succ, Nat.factorial_succ j]
  push_cast
  field_simp

open MR.Characteristic in
/-- The recursive scalar coefficients in the characteristic function agree
with the partition definition in all positive degrees. -/
theorem scalar_eq {Ω : Type*} (s : Finset Ω) (w u : Ω → ℝ) (hw : ∑ x ∈ s, w x = 1)
    (j : ℕ) (hj : 0 < j) :
    κ (raw s w u) j / j.factorial = scalar s w u j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hz := raw_zero (u := u) hw
    have hr := raw_recurrence _ hz n
    rw [← add_sum_erase _ _ (show 0 ∈ range (n+1) by simp),
      hz, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, Nat.sub_zero] at hr
    rw [scalar_step, hr]
    congr 1
    refine (eq_sub_iff_add_eq.mpr ?_)
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi0 := (mem_erase.mp hi).1
    have hi1 := mem_range.mp (mem_erase.mp hi).2
    rw [← ih (n-i+1) (by omega) (by omega), mul_div_cancel₀ _ (by positivity)]

end MR.Recurrence
end
end

/-! # CellMoments -/
section
/-!
# Signed moment tests on the actual partition

The raw moments are for the uncentred law. The coefficient on every ordered
coordinate tuple includes the indicator of membership in the chosen set J.
-/
noncomputable section
namespace MR.CellMoments
open Finset Selection Cells Norms Characteristic
open scoped Classical MR.Cumulants

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r K d j : ℕ} {lam : ℝ}
  {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {label : Ω → C} {J : Finset (Fin r)}

def κ (w : Ω → ℝ) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (d : ℕ) (I : Tuple r d) (a b : C) : ℝ :=
  Cumulants.joint (fun i => Z (I i)) (Cells.cond w label a) (Cells.cond w label b) /
    (d.factorial : ℝ)

def mask (J : Finset (Fin r)) (i : Fin r) : ℝ := if i ∈ J then 1 else 0

def moment (w : Ω → ℝ) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (J : Finset (Fin r)) (j : ℕ) (a b : C) : ℝ :=
  raw univ (sample w label (a,b)) (proj univ (entries Z) (mask J)) j

/-- Independent samples, one for each block, reorganise the product of
block moments as a single expectation. -/
lemma draws {S : Type*} [Fintype S] (p : Setoid (Fin d)) (ν : S → ℝ)
    (Y : Fin d → S → ℝ) :
    (∏ c : Quotient p, ∑ z, ν z * ∏ i ∈ MR.Recurrence.fiber p c, Y i z) =
      ∑ g : Quotient p → S, (∏ c, ν (g c)) * ∏ i, Y i (g (Quotient.mk p i)) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl (fun g _ => ?_)
  rw [prod_mul_distrib]
  congr 1
  rw [← prod_fiberwise univ (Quotient.mk p) (fun i => Y i (g (Quotient.mk p i)))]
  apply prod_congr rfl
  intro c _
  refine prod_congr rfl (fun i hi => ?_)
  rw [(mem_filter.mp hi).2]

/-- Multilinearity of the moment attached to a fixed partition, with no
restriction on repeated indices. -/
lemma block_projection (Z : Fin r → Ω → Ω → ℝ) (u v : Ω → ℝ) (t : Fin r → ℝ)
    (p : Setoid (Fin d)) :
    MR.Recurrence.blocks (raw univ (fun z : Ω × Ω => u z.1 * v z.2)
      (proj univ (entries Z) t)) p =
      ∑ I : Tuple r d, (∏ j, t (I j)) *
        Cumulants.blockMoment (fun i => Z (I i)) u v p := by
  let ν := fun z : Ω × Ω => u z.1 * v z.2
  let U := proj univ (entries Z) t
  have h : MR.Recurrence.blocks (raw univ ν U) p =
      ∑ g : Quotient p → Ω × Ω, (∏ c, ν (g c)) * ∏ i, U (g (Quotient.mk p i)) := by
    simpa only [MR.Recurrence.blocks, raw, prod_const] using draws p ν (fun _ => U)
  have h' (I : Tuple r d) : Cumulants.blockMoment (fun i => Z (I i)) u v p =
      ∑ g : Quotient p → Ω × Ω, (∏ c, ν (g c)) *
        ∏ i, entries Z (g (Quotient.mk p i)) (I i) := by
    rw [← draws p ν (fun i z => entries Z z (I i))]
    simp only [Cumulants.blockMoment, MR.Recurrence.fiber, Fintype.sum_prod_type, ν, entries]
  rw [h]
  simp only [h', mul_sum]
  rw [sum_comm (s := (univ : Finset (Tuple r d)))]
  apply sum_congr rfl
  intro g _
  unfold U proj
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl (fun I _ => ?_)
  simp only [prod_mul_distrib, mul_left_comm]

/-- The scalar Möbius cumulant of a projection is the contraction of
the joint cumulant tensor. -/
lemma cumulant_projection (Z : Fin r → Ω → Ω → ℝ) (u v : Ω → ℝ) (t : Fin r → ℝ)
    (d : ℕ) :
    MR.Recurrence.κ (raw univ (fun z : Ω × Ω => u z.1 * v z.2)
      (proj univ (entries Z) t)) d =
      ∑ I : Tuple r d, (∏ j, t (I j)) * Cumulants.joint (fun i => Z (I i)) u v := by
  simp only [MR.Recurrence.κ, block_projection, Cumulants.joint, Cumulants.cumulant, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Factorial-normalised moments of the scaled sum T S_J, T = λr. -/
def R (w : Ω → ℝ) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (lam : ℝ) (J : Finset (Fin r)) (j : ℕ) (a b : C) : ℝ :=
  (lam * r)^j / (j.factorial : ℝ) * moment w label Z J j a b

def f (w : Ω → ℝ) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (j : ℕ) (I : Tuple r j) (a b : C) : ℝ :=
  Cumulants.joint (fun i => Z (I i)) (Cells.cond w label a) (Cells.cond w label b)

def coefficient (lam : ℝ) (J : Finset (Fin r)) (j : ℕ) (I : Tuple r j) : ℝ :=
  (lam * r)^j / (j.factorial : ℝ) * ∏ i, mask J (I i)

lemma coefficient_bounds (hl : 1 ≤ lam) (J : Finset (Fin r)) (j : ℕ) (I : Tuple r j) :
    0 ≤ coefficient lam J j I ∧ coefficient lam J j I ≤ (lam * r)^j := by
  have h0 : 0 ≤ lam := by linarith
  have hn : ∀ i, 0 ≤ mask J (I i) := by intro i; unfold mask; split <;> norm_num
  have hp : (∏ i, mask J (I i)) ≤ 1 := by
    simpa only [abs_of_nonneg (prod_nonneg (fun i _ => hn i))] using
      Cumulants.abs_product_bound (fun i => mask J (I i))
        (by intro i; unfold mask; split <;> norm_num) univ
  have hj : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
  unfold coefficient
  exact ⟨mul_nonneg (by positivity) (prod_nonneg fun i _ => hn i),
    (mul_le_of_le_one_right (by positivity) hp).trans (div_le_self (by positivity) hj)⟩

omit [Fintype C] in
lemma total (w : Ω → ℝ) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (lam : ℝ) (J : Finset (Fin r)) (j : ℕ) (a b : C) :
    (∑ I, coefficient lam J j I * f w label Z j I a b) =
      (lam * r)^j * (MR.Recurrence.κ (fun k => moment w label Z J k a b) j / j.factorial) := by
  have he : MR.Recurrence.κ (fun k => moment w label Z J k a b) j = _ :=
    cumulant_projection Z (Cells.cond w label a) (Cells.cond w label b) (mask J) j
  rw [he, sum_div, mul_sum]
  apply sum_congr rfl
  intro I _
  unfold coefficient f
  ring

omit [Fintype C] in
lemma moment_zero (hw : Law w) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (J : Finset (Fin r)) (a b : C) : moment w label Z J 0 a b = 1 := by
  simp [moment, raw, (law_sample hw label (a,b)).2]

/-- The unconditional even moment is the weighted sum of the conditional
moments, including the contribution on pairs of equal cells. -/
theorem averaged (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100 : ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r : ℝ)^2)
    (label : Ω → C) (hJ : J.card = 1 ∨ J = univ) (hj : Even j)
    (hd : j ≤ ⌈4 * L r lam⌉₊) :
    Cumulants.pair (weight w label) (R w label Z lam J j) ≤
      10 * Real.exp (L r lam * J.card / r) := by
  have hp : ∀ z, proj univ (entries Z) (mask J) z = ∑ i ∈ J, Z i z.1 z.2 := by
    intro z
    simp [proj, mask, entries, ite_mul]
  have hh := even_moment hw H hr hl ht hJ hj hd
  rw [← disintegrate hw label, Fintype.sum_prod_type] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [Cumulants.pair, R, moment, raw, hp, cellPair, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype C] in
/-- Projection on the whole cube agrees with the recursively defined
scalar cumulant. The law need not be centred here. -/
theorem project_eq (hw : Law w) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (a b : C) (t : Fin r → ℝ) (d : ℕ) (hd : 0 < d) :
    Norms.project (fun I => κ w label Z d I a b) t =
      scalar univ (sample w label (a,b)) (proj univ (entries Z) t) d := by
  rw [← MR.Recurrence.scalar_eq _ _ _ (law_sample hw label (a,b)).2 d hd]
  unfold sample
  rw [cumulant_projection, sum_div]
  simp only [Norms.project, κ, mul_div_assoc]

omit [Fintype C] in
theorem scaled_recurrence (hw : Law w) (label : Ω → C) (Z : Fin r → Ω → Ω → ℝ)
    (lam : ℝ) (J : Finset (Fin r)) (n : ℕ) (a b : C) :
    ((n : ℝ) + 1) * R w label Z lam J (n+1) a b =
      ∑ j ∈ range (n+1), ((j : ℝ) + 1) *
        (∑ I, coefficient lam J (j+1) I * f w label Z (j+1) I a b) *
          R w label Z lam J (n-j) a b := by
  let M := fun k => moment w label Z J k a b
  have h := MR.Recurrence.recurrence M (moment_zero hw label Z J a b) n
  calc
    _ = (lam * r)^(n+1) * (((n : ℝ) + 1) * (M (n+1) / (n+1).factorial)) := by
      unfold R M
      ring
    _ = _ := by
      rw [h, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have he : (lam * r)^(n+1) = (lam * r)^(j+1) * (lam * r)^(n-j) := by
        rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
      rw [he, total]
      unfold M R
      ring

lemma order_range (hr : 2 ≤ r) (hl : 1 ≤ lam) (hJ : J.card = 1 ∨ J = univ)
    (hd : 2 ≤ d) (hd' : d ≤ 2 * r ^ 2) :
    Norms.order (L r lam * J.card / r) d * d ≤ ⌈4 * L r lam⌉₊ := by
  have hpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hu : 2 ≤ L r lam * J.card / r := by
    obtain ⟨h₁,h₂,_⟩ := budget hl hr
    rcases hJ with hJ|rfl
    · rw [hJ, Nat.cast_one, mul_one, show L r lam / r = diagLevel r lam by
        unfold L diagLevel
        field_simp]
      exact h₁
    rw [card_univ, Fintype.card_fin, mul_div_cancel_right₀ _ hpos.ne']
    exact h₂
  have hv : L r lam * J.card / r ≤ L r lam := by
    rw [div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin r)) (by unfold L; positivity)
  have ht : (d : ℝ) ≤ L r lam := by
    have h2 : (d : ℝ) ≤ 2 * (r : ℝ)^2 := by exact_mod_cast hd'
    have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
    have h3 : (r : ℝ)^2 ≤ (r : ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
    have h4 : 1 ≤ lam ^ 2 := one_le_pow₀ hl
    unfold L
    linarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ (r : ℝ)^3 by positivity)]
  have h := (order_bounds hu hd).2.2
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  apply le_trans _ (Nat.le_ceil _)
  linarith

/-- Signed high moments for any fixed coefficient array, from the finite
Gram law and the partition inequalities. This bound is uniform in the choice
of singleton or full coordinate set and in the test order. -/
theorem cross (hw : Law w) (H : Hypotheses K lam w Z)
    (hr : (100 : ℝ) ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r : ℝ)^2)
    (label : Ω → C) (hDr : ⌈4 * L r lam⌉₊ ≤ r^4)
    (hm : Mixed.Cuts w label Z ⌈4 * L r lam⌉₊)
    (J : Finset (Fin r)) (hJ : J.card = 1 ∨ J = univ)
    (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 2 * r^2) (θ : Tuple r d → ℝ)
    (hθ : ∀ I, |θ I| ≤ 1) :
    Norms.Cross (weight w label) (L r lam * J.card / r) d (fun a b =>
      (lam * r)^d * ∑ I, (∏ i, if I i ∈ J then (1 : ℝ) else 0) * θ I *
        κ w label Z d I a b) := by
  have hr' : 2 ≤ r := by exact_mod_cast (show (2 : ℝ) ≤ r by linarith)
  have h0 : 0 < lam := by linarith
  have hr0 : 0 < (r : ℝ) := by linarith
  have hD : 1 ≤ ⌈4 * L r lam⌉₊ := Nat.ceil_pos.mpr (by unfold L; positivity)
  have ho := order_range hr' hl hJ hd hd'
  have he : Even (Norms.order (L r lam * J.card / r) d * d) :=
    (even_two_mul _).mul_right _
  have hx := MR.Cross.of_recurrence (f := f w label Z) (c := coefficient lam J)
    (R := R w label Z lam J) hr' hD (by omega : 0 < d) ho (by positivity) ht
    (fun j I => (coefficient_bounds hl J j I).1)
    (fun j I => (coefficient_bounds hl J j I).2)
    (fun a b => by simp [R, moment_zero hw])
    (fun n _ => scaled_recurrence hw label Z lam J n)
    (fun _ e _ hs p => Mixed.lower hr' hD hDr hw H hm (d := e) hs p)
    (averaged hw H hr hl ht label hJ he ho) θ hθ
  refine Eq.mp (congrArg (Norms.Cross (weight w label) (L r lam * J.card / r) d) ?_) hx
  funext a b
  rw [mul_sum]
  refine sum_congr rfl fun I _ => ?_
  unfold coefficient mask κ f
  ring

end MR.CellMoments
end
end

/-! # PartitionSize -/
section
/-! Numerical bounds for the energy iteration and the cell-size threshold. -/

noncomputable section
namespace MR.Partition

variable {r D : ℕ} {lam : ℝ}

/-- The energy increment cannot occur J times. -/
theorem budget (hr : 100 ≤ r) (hd : 1 ≤ D) :
    (r : ℝ)^(D+1) * (r : ℝ)^(100*D) <
      ((r^(2200*D) : ℕ) : ℝ) * ((1 / (r : ℝ)^(1000*D))^2 / 4) := by
  have hR : 4 < (r : ℝ) := by exact_mod_cast (show 4 < r by omega)
  have h1 : 1 ≤ (r : ℝ) := by linarith
  have hp : 0 < (r : ℝ) := by linarith
  rw [Nat.cast_pow, div_pow, one_pow, div_div, ← mul_div_assoc, mul_one,
    lt_div_iff₀ (by positivity)]
  rw [← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
  calc
    _ < (r : ℝ)^(D+1+100*D+1000*D*2) * r :=
      mul_lt_mul_of_pos_left hR (by positivity)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by omega)

/-- A polynomial factor from the two logarithms is absorbed into r^(100D). -/
theorem polynomial_budget (hr : 100 ≤ r) (hd : 1 ≤ D) :
    8 + 20 * (D : ℝ) + 1000 * D * (r : ℝ) ≤ (r : ℝ)^(100*D) := by
  have hR : 100 ≤ (r : ℝ) := by exact_mod_cast hr
  have h1 : 1 ≤ (r : ℝ) := by linarith
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hD : (D : ℝ) ≤ (r : ℝ)^D := by
    exact_mod_cast (Nat.lt_pow_self (n := D) (a := r) (by omega)).le
  have hc : (2000 : ℝ) ≤ (r : ℝ)^2 :=
    (show (2000 : ℝ) ≤ 100^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
  calc
    _ ≤ 2000 * (D : ℝ) * r := by
      linarith only [hd', mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (D : ℝ))]
    _ ≤ (r : ℝ)^2 * (r : ℝ)^D * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc hD (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ h1 (by omega)

/-- Taking two logarithms of a convenient upper bound for the last iterate. -/
theorem log_budget (hr : 100 ≤ r) (hd : 1 ≤ D) :
    Real.log 8 + ((r^(2200*D) : ℕ) : ℝ) * Real.log ((20*D : ℕ) : ℝ) +
      ((1000*D : ℕ) : ℝ) * Real.log r ≤ (r : ℝ)^(2300*D) := by
  have hR : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hJ : 1 ≤ (r : ℝ)^(2200*D) := one_le_pow₀ hR
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  calc
    _ ≤ 8 + (r : ℝ)^(2200*D) * (20 * D) + 1000 * D * r := by
      exact add_le_add (add_le_add (Real.log_le_self (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)))
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity))
    _ ≤ (r : ℝ)^(2200*D) * (8 + 20 * D + 1000 * D * r) := by
      linarith only [hJ, mul_le_mul_of_nonneg_right hJ
        (by positivity : 0 ≤ 1000 * (D : ℝ) * r)]
    _ ≤ (r : ℝ)^(2200*D) * (r : ℝ)^(100*D) :=
      mul_le_mul_of_nonneg_left (polynomial_budget hr hd) (by positivity)
    _ = _ := by rw [← pow_add, show 2200*D + 100*D = 2300*D by omega]

/-- The extra factor of eight in the exponent accounts for K^(1/8). -/
theorem final_size (hr : 100 ≤ r) (hd : 1 ≤ D)
    (hD : (D : ℝ) ≤ 4001*lam^2*(r : ℝ)^3) :
    (((r^(1000*D))^((20*D)^(r^(2200*D))) : ℕ) : ℝ) ≤
      (Selection.threshold r lam)^((1 : ℝ)/8) := by
  have hR : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hp : 0 < (r : ℝ) := by linarith
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  let E := 10^8 * lam^2 * (r : ℝ)^3 * Real.log r
  have he : (r : ℝ)^(2300*D) ≤ Real.exp E := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp, Real.log_pow]
    unfold E
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hR)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hD, show 0 ≤ lam^2 * (r : ℝ)^3 by positivity]
  let J := r^(2200*D)
  let N := ((20*D : ℕ) : ℝ)^J
  let Q := (r : ℝ)^(1000*D)
  have hpN : 0 < N := by unfold N; positivity
  have hpQ : 0 < Q := by unfold Q; positivity
  have hh : 8 * N * Q ≤ Real.exp (Real.exp E) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
      Real.log_mul (by positivity) hpQ.ne', Real.log_mul (by norm_num) hpN.ne']
    unfold N Q
    rw [Real.log_pow, Real.log_pow]
    exact (log_budget hr hd).trans he
  rw [Nat.cast_pow, Nat.cast_pow]
  change Q^((20*D)^J) ≤ (Real.exp (Real.exp (Real.exp E)))^((1 : ℝ)/8)
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (Real.exp_pos _), Real.log_exp, Nat.cast_pow]
  have hlog : N * Real.log Q ≤ N * Q :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hpQ.le) hpN.le
  change N * Real.log Q ≤ _
  linarith only [hlog, hh]

open Finset

theorem exp_absorbs {q : ℝ} (hq : 100000 ≤ q) :
    2 * Real.exp (q/2) * Real.exp (-q) * (10 * q^2) ≤ 1 / (10 * q) := by
  have hp : 0 < q := by linarith
  have he : 200 * q^3 ≤ Real.exp (q/2) := by
    apply le_trans _ (Real.pow_div_factorial_le_exp (q/2) (by positivity) 4)
    norm_num [Nat.factorial]
    linarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ q^3 by positivity),
      show 0 ≤ q^3 by positivity]
  rw [mul_assoc 2 (Real.exp _), ← Real.exp_add, show q/2 + -q = -(q/2) by ring,
    Real.exp_neg, ← one_div, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

/-- Sum of the loss from ordered pairs involving a small cell. -/
theorem small_budget {X I : Type} [Fintype X] [Fintype I] {w : X → ℝ}
    (hw : Selection.Law w) (c : X → I) {Q : ℕ} (hq : 100000 ≤ (Q : ℝ))
    (hc : (Fintype.card I : ℝ) ≤ Real.exp ((Q : ℝ)/2)) :
    (∑ a : I × I, Cells.cellPair w c a *
      (if Real.exp (-(Q : ℝ)) ≤ Cells.weight w c a.1 ∧
        Real.exp (-(Q : ℝ)) ≤ Cells.weight w c a.2 then (0 : ℝ) else 10*(Q : ℝ)^2))
      ≤ 1/(10*(Q : ℝ)) := by
  let u := Cells.weight w c
  let t := Real.exp (-(Q : ℝ))
  let H := 10 * (Q : ℝ)^2
  have hu : Selection.Law u := Cells.law_weight hw c
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hH : 0 ≤ H := by unfold H; positivity
  have hpoint (a b : I) : u a * u b * (if t ≤ u a ∧ t ≤ u b then 0 else H) ≤
      (t * u b + u a * t) * H := by
    have hA := hu.1 a
    have hB := hu.1 b
    split_ifs with h
    · rw [mul_zero]
      positivity
    apply mul_le_mul_of_nonneg_right _ hH
    by_cases ha : t ≤ u a
    · have hb : u b ≤ t := (lt_of_not_ge (fun hb => h ⟨ha,hb⟩)).le
      exact (mul_le_mul_of_nonneg_left hb hA).trans (le_add_of_nonneg_left (mul_nonneg ht hB))
    exact (mul_le_mul_of_nonneg_right (lt_of_not_ge ha).le hB).trans
      (le_add_of_nonneg_right (mul_nonneg hA ht))
  rw [Fintype.sum_prod_type]
  apply (sum_le_sum fun a _ => sum_le_sum fun b _ => hpoint a b).trans
  have hs : (∑ a, ∑ b, (t * u b + u a * t) * H) = 2 * (Fintype.card I : ℝ) * t * H := by
    simp only [← sum_mul, sum_add_distrib, ← mul_sum, hu.2, sum_const, nsmul_eq_mul,
      card_univ, mul_one]
    ring
  rw [hs]
  apply le_trans _ (exp_absorbs hq)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) ht) hH

end MR.Partition
end
end

/-! # Partition -/
section
/-! # Energy increments and bounded local partitions

Inside one cell, divide every subcell by a single offending indicator.
The new residual is orthogonal to functions on the old subcells, so its
tensor square detects an energy gain. The resulting local partitions
are used for all large partner cells in the proof of Lemma 3.2.
-/

noncomputable section
namespace MR.Partition
open Finset Real
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

def integral (w : X → ℝ) (g : X → ℝ) := ∑ x, w x * g x

def pair (w : X → ℝ) (F : X → X → ℝ) := ∑ x, ∑ y, w x * w y * F x y

def energy (w : X → ℝ) (F : X → X → ℝ) := pair w (fun x y => F x y ^ 2)

def test (w : X → ℝ) (F : X → X → ℝ) (g : X → ℝ) :=
  pair w (fun x y => F x y * g x * g y)

def part (w : X → ℝ) (c : X → I) (i : I) (x : X) := if c x = i then w x else 0

def mass (w : X → ℝ) (c : X → I) (i : I) := ∑ x, part w c i x

def average (w : X → ℝ) (c : X → I) (g : X → ℝ) (i : I) :=
  integral (part w c i) g / mass w c i

def bit (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

def residual (w : X → ℝ) (c : X → I) (S : Finset X) (x : X) :=
  bit S x - average w c (bit S) (c x)

variable {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
  (h1 : ∑ x, w x = 1) (c : X → I)

omit [Fintype X] in
theorem bit_bounds (S : Finset X) (x : X) :
    0 ≤ bit S x ∧ bit S x ≤ 1 := by
  unfold bit
  split <;> norm_num

include hw

omit [Fintype X] [Fintype I] in
theorem part_nonneg (i : I) (x : X) : 0 ≤ part w c i x := by
  unfold part
  split
  · exact hw x
  · exact le_rfl

omit [Fintype I] in
theorem bit_integral (S : Finset X) (i : I) :
    0 ≤ integral (part w c i) (bit S) ∧ integral (part w c i) (bit S) ≤ mass w c i :=
  ⟨sum_nonneg fun x _ => mul_nonneg (part_nonneg hw c i x) (bit_bounds S x).1,
    sum_le_sum fun x _ => mul_le_of_le_one_right (part_nonneg hw c i x) (bit_bounds S x).2⟩

omit [Fintype I] in
theorem average_bounds (S : Finset X) (i : I) :
    0 ≤ average w c (bit S) i ∧ average w c (bit S) i ≤ 1 := by
  obtain ⟨ha,hb⟩ := bit_integral hw c S i
  have hp := ha.trans hb
  unfold average
  refine ⟨div_nonneg ha hp, ?_⟩
  rcases hp.eq_or_lt with e|e
  · rw [← e, div_zero]
    exact zero_le_one
  · exact (div_le_one e).mpr hb

omit [Fintype I] in
theorem residual_sq (S : Finset X) (x : X) : residual w c S x ^ 2 ≤ 1 := by
  have ha := bit_bounds S x
  have hb := average_bounds hw c S (c x)
  unfold residual
  nlinarith [mul_nonneg (show 0 ≤ 1 - (bit S x - average w c (bit S) (c x)) by linarith)
    (show 0 ≤ 1 + (bit S x - average w c (bit S) (c x)) by linarith)]

omit [Fintype I] in
/-- Each old cell sees exactly zero residual mass, including zero-mass cells. -/
theorem residual_mean (S : Finset X) (i : I) :
    integral (part w c i) (residual w c S) = 0 := by
  have he (x : X) : part w c i x * residual w c S x =
      part w c i x * (bit S x - average w c (bit S) i) := by
    by_cases hx : c x = i
    · simp [residual, hx]
    · simp [part, hx]
  unfold integral
  simp_rw [he, mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  change integral (part w c i) (bit S) -
    mass w c i * (integral (part w c i) (bit S) / mass w c i) = 0
  obtain ⟨ha,hb⟩ := bit_integral hw c S i
  by_cases hz : mass w c i = 0
  · rw [hz, zero_mul, sub_zero]
    exact le_antisymm (hb.trans_eq hz) ha
  · rw [mul_div_cancel₀ _ hz, sub_self]

theorem residual_perp (S : Finset X) (b : I → ℝ) :
    ∑ x, w x * residual w c S x * b (c x) = 0 := by
  have he : ∑ i, integral (part w c i) (residual w c S) * b i = 0 := by
    simp [residual_mean hw c]
  unfold integral at he
  simp only [sum_mul] at he
  rw [sum_comm] at he
  simpa [part, ite_mul] using he

theorem residual_tensor (S : Finset X) (B : I → I → ℝ) :
    test w (fun x y => B (c x) (c y)) (residual w c S) = 0 := by
  apply sum_eq_zero
  intro x _
  have he := congrArg (fun z => w x * residual w c S x * z) (residual_perp hw c S (B (c x)))
  simp only [mul_sum, mul_zero] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun y _ => by ring

def error (w : X → ℝ) (F : X → X → ℝ) (c : X → I) (B : I → I → ℝ) :=
  energy w (fun x y => F x y - B (c x) (c y))

def splitCell (c : X → I) (S : Finset X) (x : X) : I × Bool :=
  (c x, decide (x ∈ S))

def localGood (w : X → ℝ) (F : X → X → ℝ) (c : X → I) (δ : ℝ) :=
  ∀ S : Finset X, test w F (residual w c S) ≤ δ

omit [Fintype I] in
theorem error_nonneg (F : X → X → ℝ) (B : I → I → ℝ) : 0 ≤ error w F c B :=
  sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hw x) (hw y)) (sq_nonneg _)

include h1

/-- A rank-one correction on the split subcells removes the squared
correlation with the residual tensor. No eigenvalue decomposition is needed. -/
theorem split_gain (F : X → X → ℝ) (B : I → I → ℝ) (S : Finset X) :
    ∃ B' : I × Bool → I × Bool → ℝ, error w F (splitCell c S) B' ≤
      error w F c B - test w F (residual w c S) ^ 2 := by
  let g := residual w c S
  let z := test w F g
  let q (t : I × Bool) := (if t.2 then (1 : ℝ) else 0) - average w c (bit S) t.1
  let B' (t u : I × Bool) := B t.1 u.1 + z * q t * q u
  have he (x : X) : q (splitCell c S x) = g x := by simp [q, splitCell, g, residual, bit]
  have hB (x y : X) : B' (splitCell c S x) (splitCell c S y) =
      B (c x) (c y) + z * g x * g y := by unfold B'; rw [he, he]; rfl
  have hpt (x y : X) :
      w x*w y*(F x y - B' (splitCell c S x) (splitCell c S y))^2 ≤
        w x*w y*(F x y - B (c x) (c y))^2 -
          2*z*(w x*w y*(F x y*g x*g y)) +
          2*z*(w x*w y*(B (c x) (c y)*g x*g y)) + z^2 * (w x*w y) := by
    have hsq : g x ^ 2 * g y ^ 2 ≤ 1 :=
      (mul_le_of_le_one_left (sq_nonneg _) (residual_sq hw c S x)).trans (residual_sq hw c S y)
    have h := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (sq_nonneg z) (mul_nonneg (hw x) (hw y)))
    rw [hB]
    linarith only [h]
  refine ⟨B', (sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y).trans ?_⟩
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, mul_one]
  have hzero := residual_tensor hw c S B
  change error w F c B - 2*z*z + 2*z*test w (fun x y => B (c x) (c y)) g +
    z^2 ≤ error w F c B - z^2
  rw [show test w (fun x y => B (c x) (c y)) g = 0 from hzero]
  linarith

theorem split_until_good {F : X → X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (B : I → I → ℝ) (hE : error w F c B ≤ n * δ^2) :
    ∃ (J : Type) (_ : Fintype J) (c' : X → J), Fintype.card J ≤ Fintype.card I * 2^n ∧
      localGood w F c' δ ∧ (∀ x y, c' x = c' y → c x = c y) := by
  induction n generalizing I with
  | zero =>
    refine ⟨I, inferInstance, c, by simp, ?_, fun _ _ h => h⟩
    intro S
    by_contra! h
    obtain ⟨B', hb⟩ := split_gain hw h1 c F B S
    have hl := (error_nonneg hw (splitCell c S) F B').trans hb
    rw [Nat.cast_zero, zero_mul] at hE
    linarith [sq_pos_of_pos (hδ.trans_lt h)]
  | succ n ih =>
    by_cases hg : localGood w F c δ
    · refine ⟨I, inferInstance, c, ?_, hg, fun _ _ h => h⟩
      exact Nat.le_mul_of_pos_right _ (by positivity)
    unfold localGood at hg
    push Not at hg
    obtain ⟨S, hs⟩ := hg
    obtain ⟨B', hb⟩ := split_gain hw h1 c F B S
    have he : error w F (splitCell c S) B' ≤ n * δ^2 := by
      rw [Nat.cast_succ] at hE
      nlinarith [pow_le_pow_left₀ hδ hs.le 2]
    obtain ⟨J, hJ, c', hj, hg', hr⟩ := ih (splitCell c S) B' he
    refine ⟨J, hJ, c', ?_, hg', fun x y h => congrArg Prod.fst (hr x y h)⟩
    rw [Fintype.card_prod, Fintype.card_bool] at hj
    rw [pow_succ', ← mul_assoc]
    exact hj

/-- One partition of the cell works simultaneously against all partner
cells. For Gram F the residual test is the squared feature error. -/
theorem local_partition {F : X → X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hE : energy w F ≤ n * δ^2) :
    ∃ (J : Type) (_ : Fintype J) (c : X → J), Fintype.card J ≤ 2^n ∧ localGood w F c δ := by
  have he : error w F (fun _ => ()) (fun _ _ => 0) ≤ n * δ^2 := by simpa [error] using hE
  obtain ⟨J, hJ, c', hc, hg, _⟩ := split_until_good hw h1 _ hδ n _ he
  exact ⟨J, hJ, c', by simpa using hc, hg⟩

omit hw h1

/-- Number of splits sufficient for a large cell. -/
theorem cell_budget {Q D : ℕ} {ε : ℝ} (hq : 10000 ≤ (Q:ℝ)) (hd : 1 ≤ D)
    (hε : 1/(Q:ℝ) ≤ ε) :
    ((Q:ℝ)^(2*D))^2 ≤ ((Q^(13*D) : ℕ):ℝ) * (ε^2 / (100*(Q:ℝ)^(2*D)))^2 := by
  have hq₀ : 0 < (Q:ℝ) := by linarith
  have hq₁ : 1 ≤ (Q:ℝ) := by linarith
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hε 2) (by positivity)) 2)
    (by positivity))
  have hp : 10000 * (Q:ℝ)^(8*D+4) ≤ (Q:ℝ)^(13*D) := by
    calc
      _ ≤ Q * (Q:ℝ)^(8*D+4) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (Q:ℝ)^(8*D+4+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hq₁ (by omega)
  have he : (Q:ℝ)^(8*D+4) = ((Q:ℝ)^(2*D))^4 * (Q:ℝ)^4 := by
    rw [pow_add, ← pow_mul, show 2*D*4 = 8*D by omega]
  rw [he] at hp
  field_simp
  linarith only [hp]

theorem cell_partition {Q D : ℕ} {ε : ℝ} {F : X → X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hq : 10000 ≤ (Q:ℝ)) (hd : 1 ≤ D) (hε : 1/(Q:ℝ) ≤ ε)
    (hE : energy w F ≤ ((Q:ℝ)^(2*D))^2) :
    ∃ (J : Type) (_ : Fintype J) (c : X → J), Fintype.card J ≤ 2^(Q^(13*D)) ∧
      localGood w F c (ε^2 / (100*(Q:ℝ)^(2*D))) :=
  local_partition hw h1 (by positivity) _ (hE.trans (cell_budget hq hd hε))

theorem growth {Q D N : ℕ} (hq : 10000 ≤ (Q:ℝ)) (hd : 1 ≤ D)
    (hN : (N:ℝ) ≤ exp (Q/2)) :
    ((N * 2^(Q^(13*D)):ℕ):ℝ) ≤ exp ((Q:ℝ)^(20*D)/2) := by
  have h1 : 1 ≤ (Q:ℝ) := by linarith
  have hz : Q * (1:ℝ) ≤ (Q:ℝ)^(13*D) := by
    simpa only [pow_one,mul_one] using pow_le_pow_right₀ h1 (by omega : 1 ≤ 13*D)
  have hu : 3 * (Q:ℝ)^(13*D) ≤ (Q:ℝ)^(20*D) := by
    calc
      _ ≤ Q * (Q:ℝ)^(13*D) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q:ℝ)^(13*D+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 (by omega)
  push_cast
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul hN (pow_le_pow_left₀ (by norm_num) h2 (Q^(13*D)))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_natCast_mul, ← exp_add]
  apply exp_le_exp.mpr
  push_cast
  linarith

def cross (F : X → X → ℝ) (a b : X → ℝ) := ∑ x, ∑ y, a x * b y * F x y

def positive (F : X → X → ℝ) := (∀ x y, F x y = F y x) ∧ ∀ a, 0 ≤ cross F a a

theorem positive_gram (V : X → I → ℝ) :
    positive (fun x y => ∑ i, V x i * V y i) := by
  constructor
  · intro x y
    simp only [mul_comm]
  intro a
  have he : cross (fun x y => ∑ i, V x i * V y i) a a =
      ∑ i, (∑ x, a x * V x i)^2 := by
    simp only [cross, mul_sum]
    conv_lhs =>
      arg 2
      ext
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [he]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem cross_symm {F : X → X → ℝ} (hf : positive F) (a b : X → ℝ) :
    cross F a b = cross F b a := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [hf.1 x y, mul_comm (a x)]

theorem cross_self (F : X → X → ℝ) (w a : X → ℝ) :
    cross F (fun x => w x * a x) (fun x => w x * a x) = test w F a := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem test_le {F : X → X → ℝ} {U : ℝ} (hu : 0 < U)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (he : energy w F ≤ U^2)
    {a : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) : test w F a ≤ U := by
  have hpoint (x y : X) : 2*U*(w x*w y*(F x y*a x*a y)) ≤
      w x*w y*F x y^2 + U^2*(w x*w y) := by
    have hprod : 0 ≤ a x*a y := mul_nonneg (ha x).1 (ha y).1
    have hl : a x*a y ≤ 1 := (mul_le_of_le_one_right (ha x).1 (ha y).2).trans (ha x).2
    have hsq := mul_le_mul_of_nonneg_left (pow_le_one₀ hprod hl (n := 2)) (sq_nonneg U)
    have hg : 2*U*(F x y*a x*a y) ≤ F x y^2 + U^2 := by
      linarith only [hsq, sq_nonneg (F x y-U*(a x*a y))]
    linarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg (hw x) (hw y))]
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hpoint x y
  simp only [sum_add_distrib, ← mul_sum, h1, mul_one] at h
  change 2*U*test w F a ≤ energy w F + U^2 at h
  apply le_of_mul_le_mul_left _ hu
  linarith

theorem cross_error {F : X → X → ℝ} (hf : positive F) {U ε : ℝ}
    (hu : 0 < U) (hε : 0 < ε) {a b : X → ℝ}
    (ha : cross F a a ≤ ε^2/(100*U)) (hb : cross F b b ≤ U) :
    |cross F a b| ≤ ε/10 := by
  have hpoly (z : ℝ) :
      0 ≤ (10*U)^2 * cross F a a + (20*U*z) * cross F a b + z^2 * cross F b b := by
    have hs := hf.2 (fun x => 10*U*a x + z*b x)
    refine hs.trans_eq ?_
    conv_rhs => rw [show 20*U*z*cross F a b =
        10*U*z*cross F a b + 10*U*z*cross F b a by rw [cross_symm hf b]; ring]
    simp only [cross, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [le_div_iff₀ (by positivity)] at ha
  have ha' := mul_le_mul_of_nonneg_left ha hu.le
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg ε)
  apply (mul_le_mul_iff_right₀ (mul_pos hu hε)).mp
  rcases le_total 0 (cross F a b) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hpoly (-ε), ha', hb']
  · rw [abs_of_nonpos h]
    linarith only [hpoly ε, ha', hb']

omit [Fintype I] in
/-- Replacing the first indicator by its conditional mean costs ε/10. -/
theorem replace_one {F : X → X → ℝ} (hf : positive F) {U ε : ℝ}
    (hu : 0 < U) (hε : 0 < ε)
    (hg : localGood w F c (ε^2/(100*U)))
    {v b : X → ℝ} (hv : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x = 1)
    (he : energy v F ≤ U^2) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1) (S : Finset X) :
    |cross F (fun x => w x * bit S x) (fun y => v y * b y) -
      cross F (fun x => w x * average w c (bit S) (c x)) (fun y => v y * b y)| ≤ ε/10 := by
  have ha := (cross_self F w (residual w c S)).le.trans (hg S)
  have hc := (cross_self F v b).le.trans (test_le hu hv hv1 he hb)
  refine le_trans (le_of_eq ?_) (cross_error hf hu hε ha hc)
  apply congrArg abs
  simp only [cross, residual, mul_sub, sub_mul, sum_sub_distrib]

omit [Fintype I] in
/-- Each refinement works for every partner. -/
theorem replace_pair {J : Type} {F : X → X → ℝ}
    (hf : positive F) {U ε : ℝ} (hu : 0 < U) (hε : 0 < ε) (d : X → J)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) {v : X → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hv1 : ∑ x, v x = 1)
    (hew : energy w F ≤ U^2) (hev : energy v F ≤ U^2)
    (hg : localGood w F c (ε^2/(100*U))) (hg' : localGood v F d (ε^2/(100*U)))
    (S T : Finset X) :
    |cross F (fun x => w x * bit S x) (fun y => v y * bit T y) -
      cross F (fun x => w x * average w c (bit S) (c x))
        (fun y => v y * average v d (bit T) (d y))| ≤ ε/5 := by
  have hl := replace_one c hf hu hε hg hv hv1 hev (bit_bounds T) S
  have hr := replace_one d hf hu hε hg' hw h1 hew
    (b := fun x => average w c (bit S) (c x)) (fun x => average_bounds hw c S (c x)) T
  rw [cross_symm hf, cross_symm hf (fun x => v x * average v d (bit T) (d x))] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add hl hr).trans (by linarith))

section Corrections
variable {J : Type} {u v : X → ℝ} {F : X → X → ℝ}

def gap (F : X → X → ℝ) (u v : X → ℝ) (S T : Finset X) :=
  cross F (fun x => u x * bit S x) (fun y => v y * bit T y) -
    cross F u v * integral u (bit S) * integral v (bit T)

def localError (u v : X → ℝ) (F B : X → X → ℝ) :=
  cross (fun x y => (F x y - B x y)^2) u v

theorem preservation (hu : ∀ x, 0 ≤ u x) (S : Finset X) :
    integral u (fun x => average u c (bit S) (c x)) = integral u (bit S) := by
  have he := residual_perp hu c S (fun _ => 1)
  simp only [residual, mul_sub, mul_one, sum_sub_distrib] at he
  exact (sub_eq_zero.mp he).symm

theorem bit_mass (hu : ∀ x, 0 ≤ u x) (h1 : ∑ x, u x = 1) (S : Finset X) :
    0 ≤ integral u (bit S) ∧ integral u (bit S) ≤ 1 :=
  ⟨sum_nonneg fun x _ => mul_nonneg (hu x) (bit_bounds S x).1,
   (sum_le_sum fun x _ => mul_le_of_le_one_right (hu x) (bit_bounds S x).2).trans_eq h1⟩

theorem centered_identity (F : X → X → ℝ) (a b : X → ℝ)
    (h1 : ∑ x, u x = 1) (h2 : ∑ x, v x = 1) (B : ℝ) :
    cross (fun x y => (F x y-B)*(a x*b y - integral u a*integral v b)) u v =
      cross F (fun x => u x*a x) (fun y => v y*b y) -
        cross F u v * integral u a * integral v b := by
  have he : ∑ x, ∑ y, u x*v y * (a x * b y) = integral u a * integral v b := by
    unfold integral
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h0 : (∑ x, ∑ y, u x*v y) = 1 := by simp only [← mul_sum, h1, h2, mul_one]
  calc
    _ = cross F (fun x => u x*a x) (fun y => v y*b y) -
        cross F u v * integral u a * integral v b -
        B*(∑ x, ∑ y, u x*v y * (a x * b y)) +
        B*integral u a*integral v b*(∑ x, ∑ y, u x*v y) := by
          simp only [cross, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by rw [he,h0]; ring

theorem correction (hu : ∀ x, 0 ≤ u x) (h1 : ∑ x, u x = 1)
    (hv : ∀ x, 0 ≤ v x) (h2 : ∑ x, v x = 1)
    (F : X → X → ℝ) (B ε : ℝ) (H : X → X → ℝ) (hh : ∀ x y, H x y ^ 2 ≤ 1) :
    localError u v F (fun x y => B + ε/2 * H x y) ≤
      localError u v F (fun _ _ => B) -
        ε*cross (fun x y => (F x y-B)*H x y) u v + ε^2/4 := by
  have hp (x y : X) : u x*v y*(F x y-(B+ε/2*H x y))^2 ≤
      u x*v y*(F x y-B)^2 - ε*(u x*v y*((F x y-B)*H x y)) + ε^2/4*(u x*v y) := by
    linarith only [mul_le_mul_of_nonneg_left (hh x y)
      (mul_nonneg (sq_nonneg ε) (mul_nonneg (hu x) (hv y)))]
  have he := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hp x y
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, mul_one] at he
  exact he
end Corrections

section LocalSteps
variable {u v : X → ℝ} {F : X → X → ℝ}
theorem in_unit {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    0 ≤ p*q ∧ p*q ≤ 1 :=
  ⟨mul_nonneg hp.1 hq.1, (mul_le_of_le_one_right hp.1 hq.2).trans hp.2⟩

theorem unit_diff {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) :
    (p-q)^2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ 1-(p-q) by linarith) (show 0 ≤ 1+(p-q) by linarith)]

theorem large_step {J : Type} [Fintype J] (d : X → J)
    (hf : positive F) {U ε : ℝ} (hu : 0 < U) (hε : 0 < ε)
    (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hv : ∀ x, 0 ≤ v x) (h2 : ∑ x, v x = 1)
    (hew : energy w F ≤ U^2) (hev : energy v F ≤ U^2)
    (hg : localGood w F c (ε^2/(100*U))) (hg' : localGood v F d (ε^2/(100*U)))
    (S T : Finset X) (B : ℝ) :
    ∃ C : I → J → ℝ, localError w v F (fun x y => C (c x) (d y)) ≤
      localError w v F (fun _ _ => B) - ε*|gap F w v S T| + 9/20*ε^2 := by
  let a := average w c (bit S)
  let b := average v d (bit T)
  let H := fun i j => a i*b j - integral w (bit S)*integral v (bit T)
  have hH (i j) : H i j ^ 2 ≤ 1 :=
    unit_diff (in_unit (average_bounds hw c S i) (average_bounds hv d T j))
      (in_unit (bit_mass hw h1 S) (bit_mass hv h2 T))
  let z := cross (fun x y => (F x y-B)*H (c x) (d y)) w v
  have hdiff : |gap F w v S T - z| ≤ ε/5 := by
    have he := centered_identity F (fun x => a (c x)) (fun y => b (d y)) h1 h2 B
    unfold a b at he
    rw [preservation c hw S, preservation d hv T] at he
    unfold gap z H a b
    rw [he, sub_sub_sub_cancel_right]
    exact replace_pair c hf hu hε d hw h1 hv h2 hew hev hg hg' S T
  have hb : |gap F w v S T| ≤ |z| + ε/5 := by
    linarith [abs_sub_abs_le_abs_sub (gap F w v S T) z]
  rcases le_total 0 z with hz|hz
  · refine ⟨fun i j => B+ε/2*H i j,
      (correction hw h1 hv h2 F B ε _ (fun x y => hH (c x) (d y))).trans ?_⟩
    rw [abs_of_nonneg hz] at hb
    unfold z at hb
    linarith only [mul_le_mul_of_nonneg_left hb hε.le]
  · refine ⟨fun i j => B+(-ε)/2*H i j,
      (correction hw h1 hv h2 F B (-ε) _ (fun x y => hH (c x) (d y))).trans ?_⟩
    rw [abs_of_nonpos hz] at hb
    unfold z at hb
    linarith only [mul_le_mul_of_nonneg_left hb hε.le]

theorem small_step (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (hv : ∀ x, 0 ≤ v x)
    (h2 : ∑ x, v x = 1) (S T : Finset X) {R : ℝ} (hR : 0 < R) :
    |gap F w v S T| ≤ cross (fun x y => F x y ^ 2) w v / R + R := by
  have he := centered_identity F (bit S) (bit T) h1 h2 0
  simp only [sub_zero] at he
  unfold gap
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, ∑ y, (w x*v y * F x y ^ 2 / R + R*(w x*v y)) := by
      refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
      let b := bit S x*bit T y - integral w (bit S)*integral v (bit T)
      have hb : b^2 ≤ 1 := unit_diff (in_unit (bit_bounds S x) (bit_bounds T y))
        (in_unit (bit_mass hw h1 S) (bit_mass hv h2 T))
      have ha : |F x y * b| ≤ F x y ^ 2/R + R := by
        have h := mul_le_mul_of_nonneg_left hb (sq_nonneg R)
        have hr : F x y ^ 2/R * R = F x y ^ 2 := div_mul_cancel₀ _ hR.ne'
        apply abs_le.mpr
        constructor <;> apply le_of_mul_le_mul_left _ hR <;>
          linarith only [h, hr, sq_nonneg (F x y+R*b), sq_nonneg (F x y-R*b),sq_nonneg R,sq_nonneg (F x y)]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw x) (hv y))]
      exact (mul_le_mul_of_nonneg_left ha (mul_nonneg (hw x) (hv y))).trans (le_of_eq (by ring))
    _ = _ := by simp only [cross, sum_add_distrib, ← sum_div, ← mul_sum, h1, h2, mul_one]

end LocalSteps

open Selection Cells

/-- Disintegrate a test with the two cell labels retained as arguments. -/
theorem decompose (hw : Law w) (G : I → I → X → X → ℝ) :
    (∑ a : I × I, cellPair w c a *
      cross (G a.1 a.2) (cond w c a.1) (cond w c a.2)) =
    pair w (fun x y => G (c x) (c y) x y) := by
  simp only [cross, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he (a : I × I) :
      cellPair w c a * (cond w c a.1 x * cond w c a.2 y * G a.1 a.2 x y) =
      (weight w c a.1 * cond w c a.1 x) * (weight w c a.2 * cond w c a.2 y) * G a.1 a.2 x y := by
    unfold cellPair
    ring
  simp only [he, weighted_cond hw, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite]

def gapmax (u v : X → ℝ) (F : X → X → ℝ) :=
  univ.sup' univ_nonempty (fun p : Finset X × Finset X => |gap F u v p.1 p.2|)

theorem attain (u v : X → ℝ) (F : X → X → ℝ) :
    ∃ S T, gapmax u v F = |gap F u v S T| := by
  obtain ⟨p, _, hp⟩ := exists_mem_eq_sup' univ_nonempty (fun p : Finset X × Finset X => |gap F u v p.1 p.2|)
  exact ⟨_,_,hp⟩

def cost (w : X → ℝ) (c : X → I) (F : X → X → ℝ) :=
  ∑ a : I × I, cellPair w c a * gapmax (cond w c a.1) (cond w c a.2) F

omit [Fintype I] in
theorem local_split {F : X → X → ℝ} {Q D : ℕ} {ε : ℝ}
    (hw : Law w) (hq : 100000 ≤ (Q:ℝ)) (hd : 1 ≤ D) (hε : 1/(Q:ℝ) ≤ ε)
    (hE : ∀ i, exp (-(Q:ℝ)) ≤ weight w c i →
      energy (cond w c i) F ≤ ((Q:ℝ)^(2*D))^2) :
    ∀ i, ∃ (J : Type) (_ : Fintype J) (d : X → J), Fintype.card J ≤ 2^(Q^(13*D)) ∧
      (exp (-(Q:ℝ)) ≤ weight w c i →
        localGood (cond w c i) F d (ε^2/(100*(Q:ℝ)^(2*D)))) := by
  intro i
  by_cases h : exp (-(Q:ℝ)) ≤ weight w c i
  · have hl := law_cond hw c i
    obtain ⟨J, hJ, d, hj, hg⟩ := cell_partition hl.1 hl.2 (by linarith : 10000 ≤ (Q:ℝ))
      hd hε (hE i h)
    exact ⟨J, hJ, d, hj, fun _ => hg⟩
  exact ⟨Unit, inferInstance, fun _ => (), by simp [Nat.one_le_iff_ne_zero],
    fun h' => False.elim (h h')⟩

def penalty (w : X → ℝ) (c : X → I) (Q : ℕ) (a : I × I) :=
  if exp (-(Q:ℝ)) ≤ weight w c a.1 ∧ exp (-(Q:ℝ)) ≤ weight w c a.2
    then (0:ℝ) else 10*(Q:ℝ)^2

omit [Fintype I] in
theorem pair_step {F : X → X → ℝ} {Q D : ℕ} {ε : ℝ}
    (hw : Law w) (hq : 0 < (Q:ℝ)) (hε : 0 < ε) (hf : positive F)
    (hE : ∀ i, exp (-(Q:ℝ)) ≤ weight w c i →
      energy (cond w c i) F ≤ ((Q:ℝ)^(2*D))^2)
    {J : I → Type} [∀ i, Fintype (J i)] (d : ∀ i, X → J i)
    (hg : ∀ i, exp (-(Q:ℝ)) ≤ weight w c i →
        localGood (cond w c i) F (d i) (ε^2/(100*(Q:ℝ)^(2*D)))) (B : I → I → ℝ) :
    ∀ i j, ∃ C : J i → J j → ℝ,
      let u := cond w c i
      let v := cond w c j
      localError u v F (fun x y => C (d i x) (d j y)) ≤
        localError u v F (fun _ _ => B i j) - ε*gapmax u v F + 9/20*ε^2 +
          ε*(cross (fun x y => F x y^2) u v / (10*(Q:ℝ)^2) + penalty w c Q (i,j)) := by
  intro i j
  have hu := law_cond hw c i
  have hv := law_cond hw c j
  obtain ⟨S,T,he⟩ := attain (cond w c i) (cond w c j) F
  by_cases hb : exp (-(Q:ℝ)) ≤ weight w c i ∧ exp (-(Q:ℝ)) ≤ weight w c j
  · obtain ⟨C,hC⟩ := large_step (d i) (d j) hf (by positivity : 0 < (Q:ℝ)^(2*D))
      hε hu.1 hu.2 hv.1 hv.2 (hE i hb.1) (hE j hb.2) (hg i hb.1) (hg j hb.2) S T (B i j)
    refine ⟨C, ?_⟩
    dsimp only
    rw [he, penalty, ite_eq_left hb]
    have hpos : 0 ≤ cross (fun x y => F x y ^ 2) (cond w c i) (cond w c j) :=
      sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hu.1 x) (hv.1 y)) (sq_nonneg _)
    exact hC.trans (le_add_of_nonneg_right (by positivity))
  · refine ⟨fun _ _ => B i j, ?_⟩
    dsimp only
    rw [he, penalty, ite_eq_right hb]
    have hh := small_step (F := F) hu.1 hu.2 hv.1 hv.2 S T
      (by positivity : 0 < 10*(Q:ℝ)^2)
    linarith only [mul_le_mul_of_nonneg_left hh hε.le, sq_nonneg ε]

/-- Average the block estimates with their actual pair masses. -/
theorem combine {A : Type} [Fintype A] {v G E G' δ p : A → ℝ}
    (hv : Law v) {q ε : ℝ} (hq : 0 < q) (he : 1/q ≤ ε)
    (hE : integral v E ≤ q) (hp : integral v p ≤ 1/(10*q)) (hbad : ε < integral v δ)
    (h : ∀ a, G' a ≤ G a - ε*δ a + 9/20*ε^2 + ε*(E a / (10*q^2)+p a)) :
    integral v G' + ε^2/4 ≤ integral v G := by
  have hpos := (one_div_pos.mpr hq).trans_le he
  have hb := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (h a) (hv.1 a)
  simp only [mul_add, mul_sub, mul_left_comm (v _) ε, ← mul_div_assoc,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_div, hv.2] at hb
  have he' : integral v E / (10*q^2) + integral v p ≤ ε / 5 := by
    have hw := div_le_div_of_nonneg_right hE (by positivity : 0 ≤ 10*q^2)
    rw [show q / (10*q^2) = 1/(10*q) by field_simp] at hw
    have he'' : 1/(10*q) ≤ ε/10 := by
      rw [show 1/(10*q) = (1/q)/10 by ring]
      gcongr
    linarith
  have h₁ := mul_le_mul_of_nonneg_left he' hpos.le
  have h₂ := mul_le_mul_of_nonneg_left hbad.le hpos.le
  rw [mul_add, ← mul_div_assoc] at h₁
  unfold integral at *
  linarith only [hb,h₁,h₂,sq_nonneg ε]

/-- One faulty test gives a refinement with a definite decrease of the
squared error. The subcell types may depend on the old cell. -/
theorem improve {F : X → X → ℝ} {Q D : ℕ} {ε : ℝ}
    (hw : Law w) (hq : 100000 ≤ (Q:ℝ)) (hd : 1 ≤ D) (hε : 1/(Q:ℝ) ≤ ε)
    (hc : (Fintype.card I : ℝ) ≤ exp ((Q:ℝ)/2))
    (hf : positive F) (hglob : energy w F ≤ Q)
    (hE : ∀ i, exp (-(Q:ℝ)) ≤ weight w c i →
      energy (cond w c i) F ≤ ((Q:ℝ)^(2*D))^2)
    (hbad : ε < cost w c F) (B : I → I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (d : X → J) (proj : J → I) (C : J → J → ℝ),
      (∀ x, proj (d x) = c x) ∧ (Fintype.card J : ℝ) ≤ exp ((Q:ℝ)^(20*D)/2) ∧
        error w F d C + ε^2/4 ≤ error w F c B := by
  have hq₀ : 0 < (Q:ℝ) := by linarith
  have hε₀ := (one_div_pos.mpr hq₀).trans_le hε
  choose J inst d hsize hg using local_split c hw hq hd hε hE
  let _ : ∀ i, Fintype (J i) := inst
  choose C hstep using pair_step c hw hq₀ hε₀ hf hE d hg B
  let d' (x : X) : Sigma J := ⟨c x, d (c x) x⟩
  let C' (a b : Sigma J) := C a.1 b.1 a.2 b.2
  refine ⟨Sigma J, inferInstance, d', Sigma.fst, C', fun x => rfl, ?_, ?_⟩
  · refine le_trans ?_ (growth (by linarith : 10000 ≤ (Q:ℝ)) hd hc)
    rw [Fintype.card_sigma]
    apply Nat.cast_le.mpr
    simpa only [sum_const, card_univ, smul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => hsize i)
  let g (a : I × I) := cond w c a.1
  let g' (a : I × I) := cond w c a.2
  let L (a : I × I) := localError (g a) (g' a) F (fun _ _ => B a.1 a.2)
  let R (a : I × I) := localError (g a) (g' a) F
    (fun x y => C a.1 a.2 (d a.1 x) (d a.2 y))
  let E (a : I × I) := cross (fun x y => F x y^2) (g a) (g' a)
  let δ (a : I × I) := gapmax (g a) (g' a) F
  have hE' : integral (cellPair w c) E ≤ Q :=
    (decompose c hw (fun _ _ x y => F x y ^ 2)).le.trans hglob
  have hsum := combine (G := L) (G' := R) (δ := δ) (p := penalty w c Q)
    (law_cellPair hw c) hq₀ hε hE' (small_budget hw c hq hc) hbad (fun a => hstep a.1 a.2)
  have hL : integral (cellPair w c) L = error w F c B :=
    decompose c hw (fun i j x y => (F x y-B i j)^2)
  have hR : integral (cellPair w c) R = error w F d' C' :=
    decompose c hw (fun i j x y => (F x y-C i j (d i x) (d j y))^2)
  rwa [hL,hR] at hsum

section Iteration
variable {L : Type} [Fintype L] {F : L → X → X → ℝ} {D Q : ℕ} {ε : ℝ}

def total (w : X → ℝ) (F : L → X → X → ℝ) (c : X → I) (B : L → I → I → ℝ) :=
  ∑ j, error w (F j) c (B j)

theorem improve_family (hw : Law w) (hq : 100000 ≤ (Q:ℝ)) (hd : 1 ≤ D)
    (hε : 1/(Q:ℝ) ≤ ε) (hc : (Fintype.card I : ℝ) ≤ exp ((Q:ℝ)/2))
    (hf : ∀ j, positive (F j)) (hglob : ∀ j, energy w (F j) ≤ Q)
    (hE : ∀ i, exp (-(Q:ℝ)) ≤ weight w c i → ∀ j,
      energy (cond w c i) (F j) ≤ ((Q:ℝ)^(2*D))^2)
    {j : L} (hbad : ε < cost w c (F j)) (B : L → I → I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (d : X → J) (C : L → J → J → ℝ),
      (Fintype.card J : ℝ) ≤ exp ((Q:ℝ)^(20*D)/2) ∧
        total w F d C + ε^2/4 ≤ total w F c B := by
  obtain ⟨J,hJ,d,proj,C,hproj,hsize,hgain⟩ :=
    improve c hw hq hd hε hc (hf j) (hglob j) (fun i hi => hE i hi j) hbad (B j)
  let C' (k : L) := if k = j then C else (fun a b => B k (proj a) (proj b))
  refine ⟨J,hJ,d,C',hsize,?_⟩
  unfold total
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun k =>
    error w (F k) c (B k)) (mem_univ j), add_right_comm]
  apply add_le_add
  · simpa only [C', ite_true] using hgain
  · refine le_of_eq (sum_congr rfl fun k hk => ?_)
    simp only [C', ite_eq_right (mem_erase.mp hk).1, error, hproj]

theorem iterate (hw : Law w) (hd : 1 ≤ D) (hf : ∀ j, positive (F j)) (n : ℕ)
    (hq : 100000 ≤ (Q:ℝ)) (hε : 1/(Q:ℝ) ≤ ε)
    (hglob : ∀ j, energy w (F j) ≤ Q)
    (hE : ∀ R : ℕ, Q ≤ R → ∀ (I : Type) [Fintype I] (c : X → I) (i : I),
      exp (-(R:ℝ)) ≤ weight w c i → ∀ j,
      energy (cond w c i) (F j) ≤ ((R:ℝ)^(2*D))^2)
    (hc : (Fintype.card I : ℝ) ≤ exp ((Q:ℝ)/2))
    (B : L → I → I → ℝ) (ht : total w F c B < n * (ε^2/4)) :
    ∃ (J : Type) (_ : Fintype J) (d : X → J),
      (Fintype.card J : ℝ) ≤ exp ((Q:ℝ)^((20*D)^n)/2) ∧ ∀ j, cost w d (F j) ≤ ε := by
  induction n generalizing I Q with
  | zero =>
    have h0 : 0 ≤ total w F c B := sum_nonneg fun j _ => error_nonneg hw.1 c _ _
    simp at ht
    exact (ht.not_ge h0).elim
  | succ n ih =>
    have hq₁ : 1 ≤ (Q:ℝ) := by linarith
    have hbase : 1 ≤ 20*D := by omega
    by_cases hg : ∀ j, cost w c (F j) ≤ ε
    · refine ⟨I,inferInstance,c,hc.trans (exp_le_exp.mpr ?_),hg⟩
      exact div_le_div_of_nonneg_right (le_self_pow₀ hq₁ (by positivity)) (by norm_num)
    push Not at hg
    obtain ⟨j, hj⟩ := hg
    obtain ⟨J,hJ,d,C,hsize,hgain⟩ :=
      improve_family c hw hq hd hε hc hf hglob (hE Q le_rfl I c) hj B
    have hQQ : Q ≤ Q^(20*D) := Nat.le_self_pow (by omega) _
    have hQQ' : (Q:ℝ) ≤ ↑(Q^(20*D)) := by exact_mod_cast hQQ
    rw [pow_succ', pow_mul, ← Nat.cast_pow]
    refine ih d (hq.trans hQQ') ((one_div_le_one_div_of_le (by linarith) hQQ').trans hε)
      (fun k => (hglob k).trans hQQ') (fun R hR => hE R (hQQ.trans hR)) ?_ C ?_
    · simpa only [Nat.cast_pow] using hsize
    · rw [Nat.cast_succ] at ht
      linarith

/-- The refinement loop starts at one cell, with all approximants zero. -/
theorem partition_cost {r : ℕ} {lam : ℝ} (hr : 100 ≤ r) (hd : 1 ≤ D)
    (hD : (D:ℝ) ≤ 4001*lam^2*(r:ℝ)^3) (hw : Law w)
    (hL : Fintype.card L ≤ r^(D+1)) (hf : ∀ j, positive (F j))
    (hglob : ∀ j, energy w (F j) ≤ (r:ℝ)^(100*D))
    (hE : ∀ R : ℕ, r^(1000*D) ≤ R → ∀ (I : Type) [Fintype I] (c : X → I) (i : I),
      exp (-(R:ℝ)) ≤ weight w c i → ∀ j, energy (cond w c i) (F j) ≤ ((R:ℝ)^(2*D))^2) :
    ∃ (J : Type) (_ : Fintype J) (d : X → J),
      (Fintype.card J : ℝ) ≤ exp ((threshold r lam)^((1:ℝ)/8)/2) ∧
      ∀ j, cost w d (F j) ≤ 1/(r:ℝ)^(1000*D) := by
  let N := r^(1000*D)
  have hr' : 100 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₁ : 1 ≤ (r:ℝ) := by linarith
  have hn : 100000 ≤ (N:ℝ) := by
    unfold N
    rw [Nat.cast_pow]
    calc
      _ ≤ (100:ℝ)^3 := by norm_num
      _ ≤ (r:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hr' _
      _ ≤ _ := pow_le_pow_right₀ hr₁ (by omega)
  have he (j : L) : energy w (F j) ≤ N := by
    unfold N
    rw [Nat.cast_pow]
    exact (hglob j).trans (pow_le_pow_right₀ hr₁ (by omega))
  have hstart : (Fintype.card Unit : ℝ) ≤ exp ((N:ℝ)/2) := by
    simpa using one_le_exp (by positivity : 0 ≤ (N:ℝ)/2)
  have hb : total w F (fun _ => ()) (fun _ _ _ => 0) <
      ((r^(2200*D) : ℕ) : ℝ)*((1/(r:ℝ)^(1000*D))^2 / 4) := by
    apply lt_of_le_of_lt _ (budget hr hd)
    simp only [total, error, sub_zero]
    refine (sum_le_sum fun j _ => hglob j).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
  obtain ⟨J,hJ,d,hc,hg⟩ := iterate (fun _ : X => ()) hw hd hf _ hn
    (by simp only [N,Nat.cast_pow]; exact le_rfl) he hE hstart _ hb
  have hs := final_size hr hd hD
  rw [Nat.cast_pow] at hs
  exact ⟨J,hJ,d,hc.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right hs (by norm_num))),hg⟩

end Iteration

/-- Identify the residual correlation on two sets with the cut test
under the two conditional probability measures. -/
theorem gap_eq (F : X → X → ℝ) (u v : X → ℝ) (S T : Finset X) :
    gap F u v S T = ∑ x ∈ S, ∑ y ∈ T,
      u x*v y*(F x y - Spectral.mean u v F) := by
  have hb (x : X) (f : X → ℝ) (R : Finset X) :
      f x * bit R x = if x ∈ R then f x else 0 := by simp [bit]
  have hi (f : X → ℝ) (R : Finset X) : integral f (bit R) = ∑ x ∈ R, f x := by
    simp only [integral, hb, ← sum_filter]
    simp
  have he : cross F (fun x => u x * bit S x) (fun y => v y * bit T y) =
      ∑ x ∈ S, ∑ y ∈ T, u x*v y*F x y := by
    simp only [cross, hb, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_sum_zero, ← sum_filter]
    simp
  unfold gap
  rw [he, hi, hi]
  change _ - Spectral.mean u v F * _ * _ = _
  rw [mul_assoc, sum_mul_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem local_cut {F : X → X → ℝ} {ε : ℝ} (hc : cost w c F ≤ ε) :
    Spectral.LocalCut (weight w c) (cond w c) F ε := by
  refine ⟨fun i j => gapmax (cond w c i) (cond w c j) F, ?_, ?_⟩
  · intro a b S T
    rw [← gap_eq]
    exact le_sup' (fun p : Finset X × Finset X =>
      |gap F (cond w c a) (cond w c b) p.1 p.2|) (mem_univ (S,T))
  · rw [cost, Fintype.sum_prod_type] at hc
    exact hc

/-- A single partition works for every indexed monomial of degree ≤ D,
including all possible repetitions of colours and all possible block sizes. -/
theorem exists_cuts {r D K : ℕ} {lam : ℝ} {Z : Fin r → X → X → ℝ}
    (hr : 100 ≤ r) (hd : 1 ≤ D) (hDr : D ≤ r^4)
    (hD : (D:ℝ) ≤ 4001*lam^2*(r:ℝ)^3)
    (hw : Law w) (hz : Hypotheses K lam w Z) :
    ∃ (A : Type) (_ : Fintype A) (c : X → A),
      (Fintype.card A : ℝ) ≤ exp ((threshold r lam)^((1:ℝ)/8)/2) ∧ Mixed.Cuts w c Z D := by
  obtain ⟨A,hA,d,hc,hg⟩ := partition_cost (F := Mixed.test Z) hr hd hD hw
    (Mixed.card_tests (by omega : 2 ≤ r) D) (Mixed.positive hz.gram)
    (Mixed.global_energy hr hd hDr hw hz) (Mixed.local_energy hr hd hDr hw hz)
  exact ⟨A,hA,d,hc,fun j => local_cut d (hg j)⟩

end MR.Partition
end
end

/-! # SelectionTheorem -/
section
/-! ## The simultaneous selection proposition -/
noncomputable section
namespace MR.Sufficient
open Finset Real Cells Norms Characteristic

theorem of_cuts {Ω C : Type} [Fintype Ω] [Fintype C] {r K : ℕ} {lam : ℝ}
    {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {label : Ω → C}
    (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z)
    (hr : 100 ≤ r) (hl : 1 ≤ lam) (ht : lam * r ≤ (r : ℝ)^2)
    (hd : ⌈4 * Selection.L r lam⌉₊ ≤ r^4)
    (h : Mixed.Cuts w label Z ⌈4 * Selection.L r lam⌉₊) :
    MomentConditions w label Z lam := by
  have htest : Signed w label Z lam :=
    CellMoments.cross hw hz (by exact_mod_cast hr) hl ht label hd h
  refine ⟨tensor w label Z,tests (by omega) hw htest,?_⟩
  intro a b t d hd' _
  have he : tensor w label Z a b d =
      fun I => CellMoments.κ w label (shift w label Z a b) d I a b :=
    funext fun I => (centered_coeff hw label Z a b hd' I).symm
  rw [he]
  exact CellMoments.project_eq hw label _ a b t d (by omega)

theorem partition_estimate : PartitionEstimate := by
  intro lam hl
  have hl' : 1 ≤ lam := (Frequency.lambda_bounds hl).1
  obtain ⟨n,hn⟩ := exists_nat_ge (4001 * lam^2)
  refine ⟨max 100 n,?_⟩
  intro r hr K hK Ω _ w Z hw hz
  obtain ⟨hr100,hrn⟩ := max_le_iff.mp hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hrb : 4001 * lam^2 ≤ r := hn.trans (by exact_mod_cast hrn)
  have hlr : lam ≤ r := by nlinarith
  have ht : lam * r ≤ (r:ℝ)^2 := by rw [sq]; gcongr
  have hL : 1 ≤ lam^2 * (r:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl') (one_le_pow₀ hr')
  let D := ⌈4 * Selection.L r lam⌉₊
  have hd : 1 ≤ D := by
    apply Nat.ceil_pos.mpr
    unfold Selection.L
    linarith
  have hD : (D:ℝ) ≤ 4001 * lam^2 * (r:ℝ)^3 := by
    have h := Nat.ceil_lt_add_one (by unfold Selection.L; positivity :
      0 ≤ 4 * Selection.L r lam)
    unfold D
    unfold Selection.L at *
    linarith
  have hdr : D ≤ r^4 := by
    have h : (D:ℝ) ≤ (r:ℝ)^4 := hD.trans
      ((mul_le_mul_of_nonneg_right hrb (by positivity : 0 ≤ (r:ℝ)^3)).trans_eq (by ring))
    exact_mod_cast h
  obtain ⟨C,inst,label,hs,hcut⟩ := Partition.exists_cuts hr100 hd hdr hD hw hz
  refine ⟨C,inst,label,hs.trans ?_,of_cuts hw hz hr100 hl' ht hdr hcut⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by unfold Selection.threshold; positivity) hK (by norm_num))
    (by norm_num)

end MR.Sufficient

end
end

/-! ## Finite Gram coordinates and equation (3.1) -/
noncomputable section
namespace MR.Selection
open Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {r : ℕ} {Z : Fin r → Ω → Ω → ℝ}

/-- Each image spans a finite-dimensional subspace even if the ambient
real inner product spaces are infinite-dimensional and vary with the colour. -/
theorem gram_of_inner (E : Fin r → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (V : ∀ i, Ω → E i)
    (hZ : ∀ i x y, Z i x y = inner ℝ (V i x) (V i y)) : Gram Z := by
  intro i
  let S := Submodule.span ℝ (Set.range (V i))
  let : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range (V i))
  let v (x : Ω) : S := ⟨V i x, Submodule.subset_span (Set.mem_range_self x)⟩
  let b := stdOrthonormalBasis ℝ S
  refine ⟨Module.finrank ℝ S, fun x j => inner ℝ (b j) (v x), ?_⟩
  intro x y
  rw [hZ]
  change inner ℝ (v x) (v y) = _
  rw [← b.sum_inner_mul_inner (v x) (v y)]
  exact sum_congr rfl fun j _ => by rw [real_inner_comm (b j) (v x)]

/-- Equation (3.1) in tensor coordinates. The same coordinates work for
every list of colours, including lists with repeated entries. -/
theorem mixed_squares (hg : Gram Z) :
    ∃ (n : Fin r → ℕ) (V : ∀ i, Ω → Fin (n i) → ℝ),
      (∀ i x y, Z i x y = ∑ k, V i x k * V i y k) ∧
      ∀ (w : Ω → ℝ) (I : Type*) [Fintype I] (c : I → Fin r),
        pairMean w (fun x y => ∏ j, Z (c j) x y) =
          ∑ k : (∀ j, Fin (n (c j))), (∑ x, w x * ∏ j, V (c j) x (k j)) ^ 2 := by
  choose n V hV using hg
  refine ⟨n, V, hV, ?_⟩
  intro w I _ c
  simp only [pairMean, hV, Fintype.prod_sum, prod_mul_distrib, sq, sum_mul_sum]
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

end MR.Selection
end

/-! # Section 3. A single partition for the cumulants and the characteristic function -/
section
noncomputable section
namespace MR
open Finset Cells Frequency Characteristic
open scoped Classical

variable {Ω C : Type} [Fintype Ω] [Fintype C] {r K : ℕ} {lam : ℝ}
    {w : Ω → ℝ} {Z : Fin r → Ω → Ω → ℝ} {π : Ω → C}

/-- Lemma 3.2. One partition works for all products of joint cumulants.
We keep its moment estimates for the next lemma. -/
theorem lemma_3_2 (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z)
    (hr100 : 100 ≤ r) (hl' : 1 ≤ lam) (hrb : 4001 * lam^2 ≤ (r : ℝ)) :
    let D := ⌈4 * Selection.L r lam⌉₊
    ∃ (A : Type) (_ : Fintype A) (label : Ω → A),
      (Fintype.card A : ℝ) ≤ Real.exp ((Selection.threshold r lam) ^ (1/8 : ℝ) / 2) ∧
      (∀ (n : ℕ) (d : Fin n → ℕ), (∑ j, d j) ≤ D →
        ∀ f : ∀ j, Fin (d j) → Fin r,
        -(1 / (r : ℝ)^(100 * D)) ≤ Cumulants.pair (weight w label) (fun a b' =>
          ∏ j, Cumulants.joint (fun i => Z (f j i)) (cond w label a) (cond w label b'))) ∧
      Sufficient.MomentConditions w label Z lam := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hlr : lam ≤ r := by nlinarith
  have ht : lam * r ≤ (r:ℝ)^2 := by rw [sq]; gcongr
  have hL : 1 ≤ lam^2 * (r:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl') (one_le_pow₀ hr')
  let D := ⌈4 * Selection.L r lam⌉₊
  have hd : 1 ≤ D := by
    apply Nat.ceil_pos.mpr
    unfold Selection.L
    linarith
  have hD : (D:ℝ) ≤ 4001 * lam^2 * (r:ℝ)^3 := by
    have h := Nat.ceil_lt_add_one (by unfold Selection.L; positivity :
      0 ≤ 4 * Selection.L r lam)
    unfold D
    unfold Selection.L at *
    linarith
  have hdr : D ≤ r^4 := by
    have h : (D:ℝ) ≤ (r:ℝ)^4 := hD.trans
      ((mul_le_mul_of_nonneg_right hrb (by positivity : 0 ≤ (r:ℝ)^3)).trans_eq (by ring))
    exact_mod_cast h
  obtain ⟨C,inst,label,hs,hcut⟩ := Partition.exists_cuts hr100 hd hdr hD hw hz
  refine ⟨C,inst,label,hs,?_,Sufficient.of_cuts hw hz hr100 hl' ht hdr hcut⟩
  intro n d hd' f
  exact Mixed.lower (by omega) hd hdr hw hz hcut hd' f

/-- Lemma 3.3. The same event works throughout the cube. Here third is the
third centred tensor divided by six. The terms in the two exponentials
are the second and third moments of the centred projection divided by
two and six, respectively. -/
theorem lemma_3_3 (hw : Selection.Law w) (hz : Selection.Hypotheses K lam w Z)
    (hr : 2 ≤ r) (hl : 1 ≤ lam) (hk : Selection.threshold r lam ≤ K)
    (hρ : 10000000 ≤ radius r)
    (hs : (Fintype.card C : ℝ) ≤ Real.exp ((Selection.threshold r lam) ^ (1/8 : ℝ) / 2))
    (h : Sufficient.MomentConditions w π Z lam) :
    ∃ G : Finset (C × C), 1/2 ≤ ∑ c ∈ G, cellPair w π c ∧
      ∀ c ∈ G, (∀ i, -(1/100000 : ℝ) ≤ mean w π c Z i) ∧
        LocalFourier.Estimates lam (radius r) (sample w π c) (centered w π c Z) ∧
        ∀ t : Fin r → ℝ, (∀ i, |t i| ≤ radius r) →
          let q := sample w π c
          let u := proj univ (centered w π c Z) t
          ‖(Real.exp (raw univ q u 2 / 2) : ℂ) * phi univ q u -
            Complex.exp (↑(-(raw univ q u 3 / 6)) * Complex.I)‖ ≤ 1024001 / radius r := by
  obtain ⟨P,hP,hp⟩ := h
  obtain ⟨G,hG,hgood⟩ := Norms.good_pairs (law_weight hw π).1 (law_weight hw π).2 hl hr hP
  have hsize : (Fintype.card C : ℝ) ≤ Real.exp ((K : ℝ) ^ (1/8 : ℝ) / 2) := by
    refine hs.trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by unfold Selection.threshold; positivity) hk (by norm_num))
      (by norm_num)
  refine ⟨G ∩ bigPairs w π K, retained_mass hw π ((threshold_large hr hl).trans hk) hsize hG, ?_⟩
  intro c hgc
  obtain ⟨hcg,hcb⟩ := mem_inter.mp hgc
  obtain ⟨h₁,h₂⟩ := mem_product.mp hcb
  have est : LocalFourier.Estimates lam (radius r) (sample w π c) (centered w π c Z) :=
    (hgood c hcg).estimates (by linarith) (fun _ => rfl) rfl (hp c.1 c.2)
  refine ⟨mean_lower hz (mem_filter.mp h₁).2 (mem_filter.mp h₂).2,est,?_⟩
  intro t ht
  have hR : 1000000 ≤ radius r := by linarith
  obtain ⟨ha, h2, hM, h4⟩ := parameter_bounds hR (radius_pow r) hl
  have hR0 : 0 < radius r := by linarith
  have hsmall : 512000 / radius r ≤ 1 := (div_le_iff₀ hR0).mpr (by linarith)
  have hn : 3 ≤ 2 * r ^ 2 := by nlinarith
  have hwc := law_sample hw π c
  have hc := proj_centered univ t (fun i _ => centered_mean hw π c Z i)
  have he := characteristic_estimate (fun x _ => hwc.1 x) hwc.2 hc hn (even_two_mul _)
    (by positivity) ha h2 (est.projection univ t (fun i _ => ht i)) hM (h4.trans hsmall)
  refine he.trans ?_
  apply le_trans (add_le_add (exponential_tail hR (radius_pow r))
    (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 2)))
  exact le_of_eq (by ring)

/-- Proposition 3.1, with the exact Fourier threshold on the fixed parameter. -/
theorem proposition_3_1 (lam : ℝ) (hl : Frequency.lambdaMin ≤ lam) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ K : ℕ,
      Selection.threshold r lam ≤ K → Selection.Statement r K lam := by
  obtain ⟨hl₁,_,hb⟩ := lambda_bounds hl
  obtain ⟨n,hn⟩ := exists_nat_ge (4001 * lam^2)
  obtain ⟨m,hm,hρ⟩ := large_dimensions
  refine ⟨max (max 100 n) m,hm.trans (le_max_right _ _),?_⟩
  intro r hr K hk Ω _ w Z hw hz
  obtain ⟨hrn,hrm⟩ := max_le_iff.mp hr
  obtain ⟨hr100,hnr⟩ := max_le_iff.mp hrn
  have hr₂ := hm.trans hrm
  have hrb : 4001 * lam^2 ≤ r := hn.trans (by exact_mod_cast hnr)
  obtain ⟨C,inst,π,hs,_,h⟩ := lemma_3_2 hw hz hr100 hl₁ hrb
  obtain ⟨G,hG,hgood⟩ := lemma_3_3 hw hz hr₂ hl₁ hk (hρ r hrm).1 hs h
  rw [← disintegrate_success hw π Z, ← neg_mul]
  apply Fourier.average_cells univ G _ _ (subset_univ _)
    (fun c _ => (law_cellPair hw π).1 c) _ hG (by omega : 1 ≤ r) b_pos hb
  · intro c hc
    obtain ⟨hmean,est,_⟩ := hgood c hc
    have hwc := law_sample hw π c
    exact LocalFourier.lower hwc.1 hwc.2 hmean (centered_mean hw π c Z) (fun _ _ => rfl)
      hr₂ (hρ r hrm).1 (radius_pow r) hl (hρ r hrm).2 est
  · intro c _
    unfold Fourier.success
    apply sum_nonneg
    intro z _
    split
    · exact (law_sample hw π c).1 z
    · exact le_rfl

end MR
end
end

/-- Proposition 3.1 on all finite laws, simultaneously for all admissible λ. -/
theorem MR.selection_theorem : MR.Selection.AsymptoticStatement :=
  ⟨MR.Frequency.lambdaMin, (MR.Frequency.lambda_bounds le_rfl).1, MR.proposition_3_1⟩

/-! ## The book and the admissible-pair bound in the four-section manuscript -/

namespace MR
open Maximum
open scoped Classical

/-- Proposition 2.1. The threshold on the number of colours can depend on
λ alone. The same threshold works for every admissible K and colouring. -/
theorem proposition_2_1 (lam : ℝ) (hl : Frequency.lambdaMin ≤ lam) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ K : ℕ,
      Selection.threshold r lam ≤ K → BookStep r K (1 / (100 * lam)) := by
  have hl₁ := (Frequency.lambda_bounds hl).1
  obtain ⟨s, _, hs⟩ := proposition_3_1 lam hl
  obtain ⟨n, hn, _, hc⟩ := large_parameters lam hl₁
  refine ⟨max n s, hn.trans (le_max_left _ _), ?_⟩
  intro r hr K hk
  obtain ⟨hrn, hrs⟩ := max_le_iff.mp hr
  obtain ⟨hr₁, hlog, he, he₂, ht, hK⟩ := hc r hrn
  exact book_of_selection hl₁ hr₁ hlog he he₂ ht (hK.trans hk) (hs r hrs K hk)

/-- The test on all colours agrees with the test restricted to active
colours, since a terminal colour has the zero kernel. -/
theorem active_success {r : ℕ} (p : Model.Params r) (Q : Spines r) (X : Finset ℕ) :
    Selection.success (Selection.uniform X) (Selection.restrictKernel p.data Q X) =
      Selection.pairMean (Selection.uniform X) (fun x y =>
        if ∀ i, p.t i ≤ p.b i → -1 < p.kernel Q X i x y then 1 else 0) := by
  unfold Selection.success
  congr 1
  funext x y
  have he : (∀ i, -1 < Selection.restrictKernel p.data Q X i x y) ↔
      ∀ i, p.t i ≤ p.b i → -1 < p.kernel Q X i x y := by
    refine ⟨fun h i _ => h i, fun h i => ?_⟩
    by_cases hi : p.t i ≤ p.b i
    · exact h i hi
    · unfold Selection.restrictKernel
      rw [Model.Params.kernel_zero hi]
      norm_num
  exact if_congr he rfl rfl

/-- Lemma 4.1. The page model uses the minimizing laws on X. Bounds,
Numerics and Comparison package the preceding deterministic estimates
of Section 4, all established inside the proof of the book step.
No moment bound or probability bound is assumed. -/
theorem lemma_4_1 (lam : ℝ) (hl : Frequency.lambdaMin ≤ lam) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → ∀ K : ℕ,
      Selection.threshold r lam ≤ K → ∀ p : Model.Params r,
      p.T = lam * r → Bounds p.data → p.Numerics (K : ℝ) →
      Stability.Comparison p lam → ∀ (Q : Spines r) (X : Finset ℕ),
      Feasible p.data Q X → Unfinished p.data Q → Stable p.data Q X →
      Real.exp (-p.T) ≤ Selection.pairMean (Selection.uniform X) (fun x y =>
        if ∀ i, p.t i ≤ p.b i → -1 < p.kernel Q X i x y then 1 else 0) := by
  have hl₁ := (Frequency.lambda_bounds hl).1
  obtain ⟨s, _, hs⟩ := proposition_3_1 lam hl
  obtain ⟨n, hn, _, hc⟩ := large_parameters lam hl₁
  refine ⟨max n s, hn.trans (le_max_left _ _), ?_⟩
  intro r hr K hk p ht hb hn' cmp Q X hf hu hst
  obtain ⟨hrn, hrs⟩ := max_le_iff.mp hr
  obtain ⟨hr₁, _, _, _, _, hK⟩ := hc r hrn
  have num : Kernel.Parameters p.data K lam := ⟨hr₁, hK.trans hk, hl₁, ht, hn'.hT⟩
  have hZ := Kernel.hypotheses num hb hf hst (Stability.localData hn' cmp hf hu)
  rw [← active_success, ht]
  exact hs r hrs K hk _ _ _ (Selection.law_uniform hf.nonempty) hZ

end MR

namespace MR.Scale

/-- The precise decrement estimates for extension in Section 4.
Only the old height enters the bounds. -/
theorem extension_decrement {r T W a m α t h : ℝ} (ha : 0 < a) (haw : a ≤ W)
    (hW : W = 8*T*t) (ht : 0 < t) (hm : 1 ≤ m) (hTr : 8*T ≤ r^2)
    (hα : α = 1 / (2*t*m*slope a W h)) (hsmall : α ≤ 1/6) :
    a / (2*t) ≤ m*α ∧ m*α ≤ 4*T ∧
    -(m-1)*Real.log (1-α) ≤ 24*T/5 ∧ 24*T/5 ≤ r^2 := by
  have hw := ha.trans_le haw
  have hm₀ : 0 < m := by linarith
  have hs := slope_pos ha haw h
  have hα₀ : 0 ≤ α := by rw [hα]; positivity
  obtain ⟨hl,hh⟩ := slope_bounds ha haw h
  have he : m*α = 1 / (2*t*slope a W h) := by rw [hα]; field_simp
  have hup : m*α ≤ 4*T := by
    calc
      _ = 1 / (2*t*slope a W h) := he
      _ ≤ 1 / (2*t*(1/W)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))
      _ = 4*T := by field_simp; linarith
  refine ⟨?_, hup, ?_, by linarith [sq_nonneg r]⟩
  · rw [he]
    calc
      _ = 1 / (2*t*(1/a)) := by field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hh (by positivity))
  · linarith only [(log_loss hm hα₀ hsmall).2, hup]

end MR.Scale

/-! # SmallOuter -/
section
/-!
# Fixed numbers of colours

For an avoiding set the potential bound keeps every target above 99%
of its initial value. We apply the same bound again after each reduction.
The loss in logarithmic size is at most twice the logarithm of the
number of colours per removed spine vertex, preserving the second bound.
-/
noncomputable section
namespace MR
open Finset Real

variable {q K : ℕ}

/-- A gain per spine vertex that may depend on the number of colours. -/
def SmallBookStep (q K : ℕ) (γ : ℝ) : Prop :=
  ∀ (χ : ℕ → ℕ → Fin q), SymmetricColour χ →
  ∀ (W : Finset ℕ) (b : Fin q → ℕ), W.Nonempty →
    (∀ i, 0 < b i) → (∀ i, b i ≤ K) → Avoid χ W b →
    (∀ i, 99/100 * (K : ℝ) ≤ b i) →
    9/10 * (mass b : ℝ) * log q ≤ log W.card →
    ∃ (i : Fin q) (Q P : Finset ℕ), Pages χ W i Q P ∧
      0 < Q.card ∧ Q.card ≤ b i ∧
      (W.card : ℝ) * exp (γ * Q.card) *
       (Nat.descFactorial (b i) Q.card : ℝ) /
       (Nat.descFactorial (mass b) Q.card : ℝ) ≤ P.card

namespace SmallOuter

variable {γ δ : ℝ} {b : Fin q → ℕ} {χ : ℕ → ℕ → Fin q}

/-- A negative surplus threshold forces every coordinate to stay near K. -/
lemma near (hγ : 0 < γ) (hδ : δ ≤ γ/100) (hb : ∀ i, b i ≤ K)
    (hi : γ * ((q : ℝ)*K - mass b) - δ*K < 0) :
    (q : ℝ)*K - mass b < (K : ℝ)/100 ∧ ∀ i, 99/100 * (K : ℝ) ≤ b i := by
  have hd : (q : ℝ)*K - mass b < (K : ℝ)/100 := by
    apply lt_of_mul_lt_mul_left _ hγ.le
    linarith only [hi, mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) K)]
  refine ⟨hd, fun i => ?_⟩
  have ht : (K : ℝ) - b i ≤ ∑ a : Fin q, ((K : ℝ) - b a) :=
    single_le_sum (f := fun a => (K : ℝ) - b a) (fun a _ => sub_nonneg.mpr (by exact_mod_cast hb a)) (mem_univ i)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum] at ht
  unfold mass at hd
  linarith only [ht, hd]

/-- If the reduced target is still large, the descending factorial ratio
is at least the reciprocal of q to twice the size of the spine. -/
lemma size_loss (hq : 2 ≤ q) (hγ : 0 < γ) (hb : ∀ i, b i ≤ K)
    (i : Fin q) (j : ℕ) (hj : j ≤ b i) (hn : 99/100 * (K : ℝ) ≤ drop b i j i)
    {W P : Finset ℕ} (hw : W.Nonempty) (hp : P.Nonempty)
    (hg : (W.card : ℝ) * exp (γ * j) * (Nat.descFactorial (b i) j : ℝ) /
      (Nat.descFactorial (mass b) j : ℝ) ≤ P.card) :
    log W.card ≤ log P.card + 2 * j * log q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hb' : (mass b : ℝ) ≤ (q : ℝ) * K := by
    have h : mass b ≤ q*K := by simpa [mass] using sum_le_sum (s := univ) (fun a _ => hb a)
    exact_mod_cast h
  rw [drop, Function.update_self] at hn
  have ht : (mass b : ℝ) ≤ (q : ℝ)^2 * ((b i + 1 - j : ℕ) : ℝ) := by
    rw [sq, mul_assoc]
    refine hb'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : ((b i - j : ℕ) : ℝ) ≤ ((b i + 1 - j : ℕ) : ℝ) :=
      by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ (b i)) j
    linarith only [hn, h1, mul_le_mul_of_nonneg_right hq'
      (Nat.cast_nonneg (α := ℝ) (b i + 1 - j)), Nat.cast_nonneg (α := ℝ) K]
  have hf : (Nat.descFactorial (mass b) j : ℝ) ≤
      ((q:ℝ)^2)^j * (Nat.descFactorial (b i) j : ℝ) := by
    calc
      _ ≤ (mass b : ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow (mass b) j
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ht j
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast Nat.pow_sub_le_descFactorial (b i) j
  have hB : 0 < (Nat.descFactorial (mass b) j : ℝ) := by
    have hbB : b i ≤ mass b :=
      single_le_sum (fun a _ => Nat.zero_le (b a)) (mem_univ i)
    exact_mod_cast Nat.descFactorial_pos.mpr (hj.trans hbB)
  have hA : 0 < (Nat.descFactorial (b i) j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hj
  have hw' : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have hp' : 0 < (P.card : ℝ) := by exact_mod_cast card_pos.mpr hp
  have hsize : (W.card : ℝ) ≤ P.card * ((q:ℝ)^2)^j := by
    apply le_of_mul_le_mul_right _ hA
    calc
      _ ≤ W.card * exp (γ*j) * (Nat.descFactorial (b i) j : ℝ) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hw'.le
          (one_le_exp (by positivity))) hA.le
      _ ≤ _ := (div_le_iff₀ hB).mp hg
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf hp'.le
  have h := log_le_log hw' hsize
  rw [log_mul hp'.ne' (by positivity), log_pow, log_pow] at h
  norm_num at h
  linarith

/-- No avoiding set can maintain both the potential surplus and the
logarithmic size invariant. -/
theorem eliminate (hq : 2 ≤ q) (hγ : 0 < γ)
    (hδ : δ ≤ γ/100) (hδ' : δ ≤ log q / 100)
    (book : SmallBookStep q K γ) (hs : SymmetricColour χ)
    (W : Finset ℕ) (b : Fin q → ℕ) (hw : W.Nonempty)
    (hb : ∀ i, b i ≤ K) (ha : Avoid χ W b)
    (hi : γ * ((q : ℝ)*K - mass b) - δ*K < potential W b)
    (hl : (2 * (mass b : ℝ) - (q : ℝ)*K) * log q - δ*K ≤ log W.card) :
    False := by
  induction hn : mass b using Nat.strong_induction_on generalizing W b with
  | ind n ih =>
    obtain ⟨hd, hnear⟩ := near hγ hδ hb (hi.trans_le (potential_nonpos hq hs ha))
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog := log_pos (show (1 : ℝ) < q by linarith)
    have he : 9/10 * (mass b : ℝ) * log q ≤ log W.card := by
      refine le_trans ?_ hl
      have hm := mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) K)
      linarith only [mul_le_mul_of_nonneg_right hm hlog.le,
        mul_le_mul_of_nonneg_right hd.le hlog.le,
        mul_le_mul_of_nonneg_right hδ' (Nat.cast_nonneg (α := ℝ) K),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hlog.le]
    obtain ⟨i,Q,P,hp,hq0,hbq,hgain⟩ :=
      book χ hs W b hw (targets_pos hw ha) hb ha hnear he
    have hnext := pages_avoid hs ha hp
    obtain ⟨hPn,hstep⟩ := potential_gain W P b i Q.card _ hw hp.2.2.1 hbq hgain
    have hsum := lower_mass b i Q.card hbq
    have hb' : ∀ a, drop b i Q.card a ≤ K := by
      intro a
      by_cases ha' : a = i
      · subst a
        rw [drop, Function.update_self]
        exact (Nat.sub_le _ _).trans (hb i)
      · rw [drop, Function.update_of_ne ha']
        exact hb a
    have heq : (mass (drop b i Q.card) : ℝ) + Q.card = mass b := by exact_mod_cast hsum
    have hi' : γ * ((q : ℝ)*K - mass (drop b i Q.card)) - δ*K <
        potential P (drop b i Q.card) := by
      rw [← heq] at hi
      linarith only [hi, hstep]
    have hn' := (near hγ hδ hb' (hi'.trans_le (potential_nonpos hq hs hnext))).2 i
    have hcost := size_loss hq hγ hb i Q.card hbq hn' hw hPn hgain
    refine ih _ (show mass (drop b i Q.card) < n by omega)
      P (drop b i Q.card) hPn hb' hnext hi' ?_ rfl
    rw [← heq] at hl
    linarith only [hl, hcost]

/-- The use of K+1 in the final exponent absorbs the rounding at the root. -/
theorem diagonal (hq : 2 ≤ q) (hγ : 0 < γ)
    (hδ : δ ≤ γ/100) (hδ' : δ ≤ log q / 100)
    (book : SmallBookStep q K γ) :
    (ramsey q (K+1) : ℝ) ≤ (q:ℝ)^(q*(K+1)) * exp (-δ * (K+1 : ℝ)) := by
  let z := (q:ℝ)^(q*(K+1)) * exp (-δ * (K+1 : ℝ))
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog := log_pos (show (1 : ℝ) < q by linarith)
  have hz : 0 < z := by unfold z; positivity
  have hmargin : log 2 < (q : ℝ) * log q - δ := by
    linarith only [log_le_log (by norm_num) hq', hδ',
      mul_le_mul_of_nonneg_right hq' hlog.le, hlog]
  have hl : log z = ((q : ℝ) * log q - δ) * (K+1 : ℝ) := by
    unfold z
    rw [log_mul (by positivity) (exp_pos _).ne', log_pow, log_exp]
    push_cast
    ring
  have hone : (1 : ℝ) ≤ z := by
    apply (log_le_log_iff (by norm_num) hz).mp
    rw [log_one, hl]
    exact mul_nonneg ((log_pos (by norm_num : (1 : ℝ) < 2)).le.trans hmargin.le)
      (by positivity)
  let n := ⌊z⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hone : ((1 : ℕ) : ℝ) ≤ z)
  have hw : (range n).Nonempty := card_pos.mp (by rwa [card_range])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hz' : log z < log ((n:ℝ) + 1) := log_lt_log hz (Nat.lt_floor_add_one z)
  have hshift := log_le_log (by positivity : 0 < (n:ℝ) + 1)
    (show (n:ℝ) + 1 ≤ 2 * n by linarith)
  rw [log_mul (by norm_num) hn0.ne'] at hshift
  rw [hl] at hz'
  have hf : Forces q (K+1) n := by
    intro χ hs ha
    simp only [Nat.add_sub_cancel] at ha
    apply eliminate hq hγ hδ hδ' book hs (range n) (fun _ => K) hw (fun _ => le_rfl) ha
    · have hb := log_le_log (multi_positive _) (multi_upper q K hq)
      rw [log_pow] at hb
      push_cast at hb
      simp only [potential, card_range, mass, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.cast_mul]
      linarith only [hb, hz', hmargin, log_pos (by norm_num : (1:ℝ) < 2)]
    · simp only [card_range, mass, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, Nat.cast_mul]
      linarith only [hz', hshift, hmargin]
  have hmn := (ramsey_spec q (K+1) hq).2 (show n ∈ {m | Forces q (K+1) m} from hf)
  exact (show (ramsey q (K+1) : ℝ) ≤ n by exact_mod_cast hmn).trans (Nat.floor_le hz.le)

end SmallOuter

/-- Any positive gain, even one depending on q, suffices in the fixed range. -/
theorem small_of_book (r₀ : ℕ)
    (hbook : ∀ q, 2 ≤ q → q < r₀ → ∃ γ : ℝ, 0 < γ ∧
      ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → SmallBookStep q K γ) :
    SmallColours r₀ := by
  intro q hq hq₀
  obtain ⟨γ, hγ, K₀, hb⟩ := hbook q hq hq₀
  have hl := log_pos (show (1 : ℝ) < q by exact_mod_cast hq)
  refine ⟨min (γ/100) (log q / 100), lt_min (by positivity) (by positivity), K₀ + 1, ?_⟩
  rintro (_|K) hK
  · omega
  · simpa only [Nat.cast_add, Nat.cast_one] using
      SmallOuter.diagonal hq hγ (min_le_left _ _) (min_le_right _ _) (hb K (by omega))

end MR
end
end

/-! # Padding -/
section
/-!
# Padding a fixed number of colours

All added colours have target one and occur on no edge. The total target
increases by exactly the number of unused colours. Comparing successive
factors of the descending factorial shows that, once K is large enough,
the change in the denominator costs at most half the exponential gain.
-/

noncomputable section
namespace MR.Padding
open Finset Real

variable {q r K : ℕ} {γ : ℝ}

/-- The book assertion needed for a padded instance, with the size
hypotheses expressed in terms of the number of original colours. -/
def PaddedBook (q r K : ℕ) (γ : ℝ) : Prop :=
  ∀ (χ : ℕ → ℕ → Fin r), SymmetricColour χ →
  ∀ (W : Finset ℕ) (b : Fin r → ℕ), W.Nonempty →
    (∀ i, 0 < b i) → (∀ i, b i ≤ K) → Avoid χ W b →
    (∀ i, b i = 1 ∨ (99/100:ℝ) * K ≤ b i) →
    (99/100:ℝ) * q * K ≤ mass b → (mass b:ℝ) ≤ (101/100:ℝ) * q * K →
    (88/100:ℝ) * mass b * log q ≤ log W.card →
    ∃ (i : Fin r) (Q P : Finset ℕ), Pages χ W i Q P ∧
      0 < Q.card ∧ Q.card ≤ b i ∧
      (W.card : ℝ) * exp (γ * Q.card) * (Nat.descFactorial (b i) Q.card : ℝ) /
       (Nat.descFactorial (mass b) Q.card : ℝ) ≤ P.card

def pad (_ : q ≤ r) (b : Fin q → ℕ) (i : Fin r) : ℕ :=
  if h : i.val < q then b ⟨i.val, h⟩ else 1

def colour (hqr : q ≤ r) (χ : ℕ → ℕ → Fin q) (x y : ℕ) :=
  Fin.castLE hqr (χ x y)

@[simp] lemma pad_cast (hqr : q ≤ r) (b : Fin q → ℕ) (i : Fin q) :
    pad hqr b (Fin.castLE hqr i) = b i := by
  simp [pad]

lemma mass_pad (hqr : q ≤ r) (b : Fin q → ℕ) :
    mass (pad hqr b) = mass b + (r - q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hqr
  unfold mass
  rw [Fin.sum_univ_add]
  simp [pad]

lemma symmetric (hqr : q ≤ r) {χ : ℕ → ℕ → Fin q} (hs : SymmetricColour χ) :
    SymmetricColour (colour hqr χ) := by
  intro x y
  exact congrArg (Fin.castLE hqr) (hs x y)

lemma mono_of_cast (hqr : q ≤ r) {χ : ℕ → ℕ → Fin q} {Q : Finset ℕ} {i : Fin q}
    (h : Mono (colour hqr χ) (Fin.castLE hqr i) Q) : Mono χ i Q :=
  fun x hx y hy hxy => Fin.castLE_injective hqr (h x hx y hy hxy)

lemma avoid (hqr : q ≤ r) {χ : ℕ → ℕ → Fin q} {W : Finset ℕ} {b : Fin q → ℕ}
    (ha : Avoid χ W b) : Avoid (colour hqr χ) W (pad hqr b) := by
  intro i Q hQ hmono
  by_cases hi : i.val < q
  · let j : Fin q := ⟨i.val, hi⟩
    have he : i = Fin.castLE hqr j := Fin.ext rfl
    rw [he] at hmono ⊢
    rw [pad_cast]
    exact ha j Q hQ (mono_of_cast hqr hmono)
  rw [pad, dite_eq_right hi]
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have he := congrArg Fin.val (hmono x hx y hy hxy)
  exact hi (he ▸ (χ x y).isLt)

lemma pages_of_cast (hqr : q ≤ r) {χ : ℕ → ℕ → Fin q} {W Q P : Finset ℕ} {i : Fin q}
    (h : Pages (colour hqr χ) W (Fin.castLE hqr i) Q P) : Pages χ W i Q P :=
  ⟨h.1, mono_of_cast hqr h.2.1, h.2.2.1, h.2.2.2.1,
    fun x hx y hy => Fin.castLE_injective hqr (h.2.2.2.2 x hx y hy)⟩

lemma targets (hqr : q ≤ r) (hK : 1 ≤ K) {b : Fin q → ℕ}
    (hp : ∀ i, 0 < b i) (hb : ∀ i, b i ≤ K)
    (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i) :
    (∀ i, 0 < pad hqr b i) ∧ (∀ i, pad hqr b i ≤ K) ∧
    (∀ i, pad hqr b i = 1 ∨ 99/100 * (K : ℝ) ≤ pad hqr b i) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · unfold pad
    split
    · exact hp _
    · exact Nat.zero_lt_one
  · unfold pad
    split
    · exact hb _
    · exact hK
  · unfold pad
    split
    · exact Or.inr (hn _)
    · exact Or.inl rfl

lemma mass_lower {b : Fin q → ℕ} (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i) :
    99/100 * (q : ℝ) * K ≤ mass b := by
  rw [mass, Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => hn i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma two_colours (hq : 2 ≤ q) (K : ℕ) : 2 * (K : ℝ) ≤ (q : ℝ) * K :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)

lemma size (hq : 2 ≤ q) (hqr : q ≤ r) (hK : 100 * r ≤ K)
    {W : Finset ℕ} {b : Fin q → ℕ} (hb : ∀ i, b i ≤ K)
    (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i)
    (hw : 9/10 * (mass b : ℝ) * log q ≤ log W.card) :
    99/100 * (q : ℝ) * K ≤ mass (pad hqr b) ∧
    (mass (pad hqr b) : ℝ) ≤ 101/100 * q * K ∧
    88/100 * (mass (pad hqr b) : ℝ) * log q ≤ log W.card := by
  have hu : (mass b : ℝ) ≤ q * (K : ℝ) := by
    have h : mass b ≤ q * K := by
      simpa [mass] using sum_le_sum (s := univ) (fun i _ => hb i)
    exact_mod_cast h
  have hl := mass_lower hn
  have hs : 100 * ((r - q : ℕ) : ℝ) ≤ K := by
    exact_mod_cast (Nat.mul_le_mul_left 100 (Nat.sub_le r q)).trans hK
  have h2 := two_colours hq K
  have hlog : 0 ≤ log (q : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  rw [mass_pad, Nat.cast_add]
  refine ⟨hl.trans (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · linarith only [hs, h2, hu, Nat.cast_nonneg (α := ℝ) (r-q)]
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hlog) hw
    linarith only [hs, h2, hl, Nat.cast_nonneg (α := ℝ) (r-q)]

/-- For each of the first K factors the unpadded denominator is at
least K/2. The additional r−q units thus cost at most exp(γ/2). -/
theorem denominator (hq : 2 ≤ q) (hqr : q ≤ r) (hγ : 0 < γ)
    (hK : (r : ℝ) ≤ γ / 4 * K) {b : Fin q → ℕ}
    (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i) {j : ℕ} (hj : j ≤ K) :
    (Nat.descFactorial (mass (pad hqr b)) j : ℝ) ≤
      exp (γ / 2 * j) * (Nat.descFactorial (mass b) j : ℝ) := by
  rw [mass_pad, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, mul_comm (γ / 2), Real.exp_natCast_mul,
    ← card_range j, ← prod_const, card_range, ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
  intro i hi
  have hiK : (i : ℝ) ≤ K := by exact_mod_cast (mem_range.mp hi).le.trans hj
  have hl : (K : ℝ) / 2 ≤ (mass b : ℝ) - i := by
    linarith only [mass_lower hn, two_colours hq K, hiK, Nat.cast_nonneg (α := ℝ) K]
  have hib : i ≤ mass b := by
    have h : (i : ℝ) ≤ mass b := by linarith
    exact_mod_cast h
  have hm : ((r-q : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r q
  rw [Nat.cast_sub (hib.trans (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_sub hib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp (γ / 2))
    (show 0 ≤ (mass b : ℝ) - i by linarith))
  linarith only [hm, hK, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ γ / 2)]

theorem compare (hq : 2 ≤ q) (hqr : q ≤ r) (hγ : 0 < γ)
    (hK : (r : ℝ) ≤ γ / 4 * K) {b : Fin q → ℕ}
    (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i) (hb : ∀ i, b i ≤ K)
    (i : Fin q) {j : ℕ} (hj : j ≤ b i) (N : ℕ) :
    (N : ℝ) * exp (γ / 2 * j) * (Nat.descFactorial (b i) j : ℝ) /
      (Nat.descFactorial (mass b) j : ℝ) ≤
    (N : ℝ) * exp (γ * j) * (Nat.descFactorial (b i) j : ℝ) /
      (Nat.descFactorial (mass (pad hqr b)) j : ℝ) := by
  have hbm : j ≤ mass b := hj.trans (single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
    (mem_univ i))
  have hpm : j ≤ mass (pad hqr b) := by
    rw [mass_pad]
    exact hbm.trans (Nat.le_add_right _ _)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hbm))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hpm))]
  refine (mul_le_mul_of_nonneg_left (denominator hq hqr hγ hK hn (hj.trans (hb i)))
    (by positivity)).trans_eq ?_
  have he : exp (γ * j) = exp (γ / 2 * j) * exp (γ / 2 * j) := by
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- A positive lower bound forces at least one page vertex. Its edge
to the nonempty spine witnesses that the colour is an original one. -/
theorem unpad (hq : 2 ≤ q) (hqr : q ≤ r) (hγ : 0 < γ)
    (hK : (r : ℝ) ≤ γ / 4 * K) {b : Fin q → ℕ}
    (hn : ∀ i, 99/100 * (K : ℝ) ≤ b i) (hb : ∀ i, b i ≤ K)
    {χ : ℕ → ℕ → Fin q} {W Q P : Finset ℕ} (hw : W.Nonempty) {i : Fin r}
    (hpages : Pages (colour hqr χ) W i Q P)
    (hQ : 0 < Q.card) (hj : Q.card ≤ pad hqr b i)
    (hg : (W.card : ℝ) * exp (γ * Q.card) * (Nat.descFactorial (pad hqr b i) Q.card : ℝ) /
      (Nat.descFactorial (mass (pad hqr b)) Q.card : ℝ) ≤ P.card) :
    ∃ a : Fin q, Pages χ W a Q P ∧ 0 < Q.card ∧ Q.card ≤ b a ∧
      (W.card : ℝ) * exp (γ / 2 * Q.card) * (Nat.descFactorial (b a) Q.card : ℝ) /
       (Nat.descFactorial (mass b) Q.card : ℝ) ≤ P.card := by
  have hm : Q.card ≤ mass (pad hqr b) :=
    hj.trans (single_le_sum (f := pad hqr b) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hp : 0 < (P.card : ℝ) := by
    have hw' := card_pos.mpr hw
    have hp' := Nat.descFactorial_pos.mpr hj
    have hm' := Nat.descFactorial_pos.mpr hm
    exact lt_of_lt_of_le (by positivity) hg
  obtain ⟨x, hx⟩ := card_pos.mp hQ
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  have he : Fin.castLE hqr (χ x y) = i := hpages.2.2.2.2 x hx y hy
  rw [← he] at hpages
  rw [← he, pad_cast] at hj hg
  exact ⟨χ x y, pages_of_cast hqr hpages, hQ, hj,
    (compare hq hqr hγ hK hn hb (χ x y) hj W.card).trans hg⟩

theorem step (hq : 2 ≤ q) (hqr : q ≤ r) (hγ : 0 < γ)
    (hk : 100 * r ≤ K) (hK : (r : ℝ) ≤ γ / 4 * K) (hbook : PaddedBook q r K γ) :
    SmallBookStep q K (γ / 2) := by
  intro χ hs W b hw hp hb ha hn hsize
  obtain ⟨hp', hb', hn'⟩ := targets hqr (show 1 ≤ K by omega) hp hb hn
  obtain ⟨hlo, hhi, hw'⟩ := size hq hqr hk hb hn hsize
  obtain ⟨i, Q, P, hpages, hQ, hj, hg⟩ :=
    hbook (colour hqr χ) (symmetric hqr hs) W (pad hqr b) hw hp' hb' (avoid hqr ha)
      hn' hlo hhi hw'
  obtain ⟨a, hit⟩ := unpad hq hqr hγ hK hn hb hw hpages hQ hj hg
  exact ⟨a, Q, P, hit⟩

/-- Once q, r and the gain are fixed, the two additional size
conditions are absorbed by raising the lower threshold for K. -/
theorem transfer (hq : 2 ≤ q) (hqr : q ≤ r) (hγ : 0 < γ)
    (hp : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → PaddedBook q r K γ) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → SmallBookStep q K (γ / 2) := by
  obtain ⟨K₀, h₀⟩ := hp
  refine ⟨max K₀ (max (100*r) ⌈(r:ℝ) / (γ/4)⌉₊), fun K hk => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hk
  obtain ⟨h3, h4⟩ := max_le_iff.mp h2
  have hK : (r : ℝ) ≤ γ / 4 * K := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.ceil_le.mp h4)
  exact step hq hqr hγ h3 hK (h₀ K h1)

theorem small (r₀ : ℕ)
    (h : ∀ q, 2 ≤ q → q < r₀ → ∃ (r : ℕ) (γ : ℝ), q ≤ r ∧ 0 < γ ∧
      ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → PaddedBook q r K γ) : SmallColours r₀ := by
  apply small_of_book
  intro q hq hq₀
  obtain ⟨r, γ, hqr, hγ, hp⟩ := h q hq hq₀
  exact ⟨γ / 2, by positivity, transfer hq hqr hγ hp⟩

end MR.Padding
end
end

/-! # SmallProfile -/
section
/-! Degree profiles for a fixed number of colours after padding with dummy colours. -/

noncomputable section
namespace MR.SmallProfile
open Real Finset Lengths Maximum

variable {r K : ℕ} {χ : ℕ → ℕ → Fin r} {W : Finset ℕ}
  {b : Fin r → ℕ} {q₀ : ℕ} {T : ℝ} {i : Fin r}

def gamma (q₀ : ℕ) (T : ℝ) := log q₀ / (10000 * T)

def target (W : Finset ℕ) (b : Fin r → ℕ) (q₀ : ℕ) (T : ℝ) (i : Fin r) (j : ℕ) :=
  (W.card : ℝ) * exp (gamma q₀ T * j) * ((b i).descFactorial j : ℝ) /
    ((mass b).descFactorial j : ℝ)

/-- The negation of the conclusion of the book assertion for the current colouring. -/
def NoBook (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (b : Fin r → ℕ) (q₀ : ℕ) (T : ℝ) :=
  ¬ ∃ (i : Fin r) (Q P : Finset ℕ), Pages χ W i Q P ∧
    0 < Q.card ∧ Q.card ≤ b i ∧ target W b q₀ T i Q.card ≤ P.card

def degree (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (x : ℕ) (i : Fin r) :=
  ((common χ W i {x}).card : ℝ) / W.card

def stepSize (b : Fin r → ℕ) (q₀ : ℕ) (T : ℝ) := gamma q₀ T * mass b / (20 * r)

def margin (b : Fin r → ℕ) (q₀ : ℕ) (T : ℝ) (i : Fin r) :=
  (11 / 10) * log q₀ * b i / (100 * T) + stepSize b q₀ T

theorem degree_sum (χ : ℕ → ℕ → Fin r) {x : ℕ} (hx : x ∈ W) :
    ∑ i, degree χ W x i = 1 - 1 / (W.card : ℝ) := by
  have hw : 0 < W.card := card_pos.mpr ⟨x, hx⟩
  have hw' : (0 : ℝ) < W.card := by exact_mod_cast hw
  have he (i : Fin r) : common χ W i {x} =
      (W.erase x).filter (fun y => χ x y = i) := by
    ext y
    simp only [common, mem_filter, mem_singleton, forall_eq, mem_erase]
    tauto
  simp only [degree, he, ← sum_div, ← Nat.cast_sum]
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ _ => mem_univ _),
    card_erase_of_mem hx, Nat.cast_sub hw, Nat.cast_one, sub_div, div_self hw'.ne']

theorem degree_deficit (hn : NoBook χ W b q₀ T) (hb : 0 < b i)
    (hB : 0 < (mass b : ℝ)) {x} (hx : x ∈ W) :
    0 < (b i : ℝ) - exp (-gamma q₀ T) * mass b * degree χ W x i := by
  have hw : 0 < W.card := card_pos.mpr ⟨x, hx⟩
  have hw' : (0 : ℝ) < W.card := by exact_mod_cast hw
  have hmono : Mono χ i {x} := by simp [Mono]
  have ht : ((common χ W i {x}).card : ℝ) < target W b q₀ T i 1 := by
    by_contra! h
    exact hn ⟨i, {x}, _, common_pages (singleton_subset_iff.mpr hx) hmono,
      by simp, by rw [card_singleton]; exact hb, by simpa using h⟩
  simp [target] at ht
  rw [degree, exp_neg]
  field_simp
  rw [lt_div_iff₀ hB] at ht
  linarith

/-- A nonempty common rounded class in the original vertex set. -/
structure Data (χ : ℕ → ℕ → Fin r) (W : Finset ℕ) (b : Fin r → ℕ) (q₀ K : ℕ) (T : ℝ) where
  X₀ : Finset ℕ
  h : Fin r → ℝ
  subset : X₀ ⊆ W
  nonempty : X₀.Nonempty
  log_size : log (W.card : ℝ) - 23*r*log 2 ≤ log (X₀.card : ℝ)
  profile : ∀ x ∈ X₀, ∀ i, rounded (stepSize b q₀ T)
    ((b i : ℝ) - exp (-gamma q₀ T) * mass b * degree χ W x i) = h i
  avoid : Avoid χ W b
  noBook : NoBook χ W b q₀ T
  rpos : (0 : ℝ) < r
  Tpos : 0 < T
  logpos : 0 < log (q₀:ℝ)
  γpos : 0 < gamma q₀ T
  Bpos : (0 : ℝ) < mass b
  fraction : ∀ i, (b i : ℝ) / mass b ≤ 51 / 100
  rounding : (mass b : ℝ) / W.card ≤ r * stepSize b q₀ T
  large : (r : ℝ) ≤ gamma q₀ T * mass b / 20
  hr : (100:ℝ) ≤ r
  hq : 2 ≤ q₀
  hqr : q₀ ≤ r
  hT : (r:ℝ) ≤ T
  hTmax : T ≤ (r:ℝ)^2
  hK : (r:ℝ)^1000 ≤ K
  hb : ∀ i, b i = 1 ∨ ((99/100:ℝ)*K ≤ b i ∧ b i ≤ K)
  hlow : (99/100:ℝ)*q₀*K ≤ mass b
  hhigh : (mass b:ℝ) ≤ 101/100*q₀*K
  hN : (88/100:ℝ)*mass b*log q₀ ≤ log W.card
  hqq : (q₀:ℝ)^2 ≤ r
  hscale : 1000000 * T^2 * Real.log (r:ℝ) ≤ (r:ℝ)^3

namespace Data

variable (D : Data χ W b q₀ K T)

def t (i : Fin r) := prescribedLength (b i) (mass b) (D.h i) (margin b q₀ T i)
def p (i : Fin r) := exp (gamma q₀ T) * ((b i : ℝ) - D.h i) / mass b
def a (i : Fin r) := (D.t i : ℝ) * margin b q₀ T i / b i
def M (i : Fin r) := exp (1/100) / D.p i
def q (i : Fin r) :=
  if D.t i ≤ b i then (W.card : ℝ) * D.p i ^ D.t i * exp (-D.a i) else 1

include D

theorem Wpos : 0 < (W.card : ℝ) := by
  exact_mod_cast (D.nonempty.mono D.subset).card_pos

theorem bpos (i : Fin r) : 0 < b i := targets_pos (D.nonempty.mono D.subset) D.avoid i

theorem b_lt (i : Fin r) : b i < mass b := by
  have h := (div_le_iff₀ D.Bpos).mp (D.fraction i)
  have hh : (b i : ℝ) < mass b := by linarith [D.Bpos]
  exact_mod_cast hh

theorem upos : 0 < stepSize b q₀ T :=
  div_pos (mul_pos D.γpos D.Bpos) (mul_pos (by norm_num) D.rpos)

theorem rup : (r : ℝ) * stepSize b q₀ T = gamma q₀ T * mass b / 20 := by
  have := D.rpos
  unfold stepSize
  field_simp

theorem u_le_margin (i : Fin r) : stepSize b q₀ T ≤ margin b q₀ T i := by
  have := D.logpos
  have := D.Tpos
  unfold margin
  exact le_add_of_nonneg_left (by positivity)

theorem margin_pos (i : Fin r) : 0 < margin b q₀ T i := D.upos.trans_le (D.u_le_margin i)

theorem hpos (i : Fin r) : 0 < D.h i := by
  obtain ⟨x, hx⟩ := D.nonempty
  have hd := degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)
  exact hd.trans_le ((rounded_bounds D.upos hd.le).1.trans_eq (D.profile x hx i))

theorem tpos (i : Fin r) : 0 < D.t i := by unfold t prescribedLength; omega

theorem terminal (hi : ¬ D.t i ≤ b i) : D.t i = b i + 1 := by
  unfold t prescribedLength at *
  omega

theorem sum_h : ∑ i, D.h i ≤ gamma q₀ T * mass b + (mass b : ℝ)/W.card + r * stepSize b q₀ T := by
  obtain ⟨x, hx⟩ := D.nonempty
  simp_rw [← D.profile x hx]
  exact deficit_sum D.Wpos D.Bpos.le D.upos D.γpos.le (by simp [mass]) (degree_sum χ (D.subset hx))
    (fun i => (degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)).le)

theorem b_le (i : Fin r) : b i ≤ K := by
  rcases D.hb i with h | h
  · rw [h]
    have hr : (1:ℝ) ≤ r := by linarith [D.hr]
    exact_mod_cast ((one_le_pow₀ hr).trans D.hK)
  · exact h.2

theorem active (hi : D.t i ≤ b i) :
    D.h i + margin b q₀ T i ≤ (b i : ℝ) / 2 ∧
    2 * stepSize b q₀ T ≤ (D.t i : ℝ) - 1 := by
  obtain ⟨ht, hh⟩ := active_bounds (t := D.t i) (d := D.h i) (v := margin b q₀ T i) (D.b_lt i) rfl hi
  have ht1 : (1 : ℝ) ≤ D.t i := by exact_mod_cast (D.tpos i)
  have hnn := mul_nonneg (div_nonneg (Nat.cast_nonneg (b i)) D.Bpos.le)
    (sub_nonneg.mpr ht1)
  exact ⟨hh, by linarith [D.hpos i, D.u_le_margin i]⟩

theorem lower_p (hi : D.t i ≤ b i) : (b i : ℝ)/(2 * mass b) ≤ D.p i := by
  have hB := D.Bpos
  have hd : (b i : ℝ)/2 ≤ b i - D.h i :=
    by linarith [(D.active hi).1, D.margin_pos i]
  unfold p
  rw [← div_div, div_le_div_iff_of_pos_right hB]
  exact hd.trans (le_mul_of_one_le_left ((by positivity : (0 : ℝ) ≤ b i / 2).trans hd)
    (Real.one_le_exp D.γpos.le))

theorem ppos (i : Fin r) (hi : D.t i ≤ b i) : 0 < D.p i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  exact lt_of_lt_of_le (div_pos hb (mul_pos (by norm_num) D.Bpos)) (D.lower_p hi)

theorem degree_lower (i : Fin r) (_hi : D.t i ≤ b i) (x) (hx : x ∈ D.X₀) :
    (W.card : ℝ) * D.p i ≤ (common χ W i {x}).card := by
  have hd := degree_deficit D.noBook (D.bpos i) D.Bpos (D.subset hx)
  have hh := (rounded_bounds D.upos hd.le).1.trans_eq (D.profile x hx i)
  have hb : (b i : ℝ) - D.h i ≤ exp (-gamma q₀ T) * mass b * degree χ W x i := by linarith
  have hb' := mul_le_mul_of_nonneg_left hb (exp_pos (gamma q₀ T)).le
  rw [← mul_assoc, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at hb'
  have hW := D.Wpos
  have hp : D.p i ≤ degree χ W x i :=
    (div_le_iff₀ D.Bpos).mpr (by rwa [mul_comm (degree χ W x i)])
  rw [degree] at hp
  rw [mul_comm]
  exact (le_div_iff₀ hW).mp hp

theorem p_le_one (hi : D.t i ≤ b i) : D.p i ≤ 1 := by
  obtain ⟨x, hx⟩ := D.nonempty
  apply le_of_mul_le_mul_left _ D.Wpos
  rw [mul_one]
  exact (D.degree_lower i hi x hx).trans (by exact_mod_cast card_le_card (filter_subset _ _))

theorem apos (i : Fin r) : 0 < D.a i := by
  have ht : (0 : ℝ) < D.t i := by exact_mod_cast D.tpos i
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  exact div_pos (mul_pos ht (D.margin_pos i)) hb

theorem a_upper (hi : D.t i ≤ b i) : D.a i ≤ (D.t i : ℝ)/2 := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hv : margin b q₀ T i ≤ (b i : ℝ)/2 := by linarith [(D.active hi).1, D.hpos i]
  apply (div_le_iff₀ hb).mpr
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (D.t i))]

theorem a_lower (hi : D.t i ≤ b i) :
    2 * stepSize b q₀ T ^ 2 / K ≤ D.a i := by
  have hb : (0 : ℝ) < b i := by exact_mod_cast D.bpos i
  have hu := D.upos
  have ht : 2 * stepSize b q₀ T ≤ D.t i := by linarith [(D.active hi).2]
  calc
    _ ≤ (2 * stepSize b q₀ T) * stepSize b q₀ T / (b i : ℝ) := by
      rw [mul_assoc, ← sq]
      exact div_le_div_of_nonneg_left (by positivity) hb (by exact_mod_cast D.b_le i)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul ht (D.u_le_margin i) hu.le (by positivity)) hb.le

theorem qpos (i : Fin r) : 0 < D.q i := by
  unfold q
  split
  · exact mul_pos (mul_pos D.Wpos (pow_pos (D.ppos i ‹_›) _)) (exp_pos _)
  · norm_num

theorem Mpos (hi : D.t i ≤ b i) : 0 < D.M i := div_pos (exp_pos _) (D.ppos i hi)

theorem logM_nonneg (hi : D.t i ≤ b i) : 0 ≤ log (D.M i) := by
  apply log_nonneg
  exact (one_le_div (D.ppos i hi)).mpr ((D.p_le_one hi).trans (one_le_exp (by norm_num)))

theorem gamma_mass : gamma q₀ T * mass b = (1/10000:ℝ) * mass b * log q₀ / T := by
  have := D.Tpos
  unfold gamma
  field_simp

theorem sum_h_bound :
    ∑ i, D.h i ≤ (11/100000:ℝ)*mass b*log q₀/T := by
  rw [show (11/100000:ℝ)*mass b*log q₀/T = 11/10*(gamma q₀ T*mass b) by
    rw [D.gamma_mass]; ring]
  linarith only [D.sum_h, D.rounding, D.rup]

theorem sum_margin :
    ∑ i, margin b q₀ T i = (2201/200000:ℝ)*mass b*log q₀/T := by
  have hmass : ∑ i, (b i : ℝ) = mass b := by simp [mass]
  simp only [margin, sum_add_distrib, ← sum_div, ← mul_sum, hmass, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, D.rup, D.gamma_mass]
  have := D.Tpos
  field_simp
  ring

theorem sum_t : ∑ i, (D.t i : ℝ) ≤ (1/20:ℝ)*mass b*log q₀/T := by
  have h := total_length (d := D.h) (v := margin b q₀ T) (by norm_num) D.fraction
    (fun i => add_nonneg (D.hpos i).le (D.margin_pos i).le)
  change (∑ i, (D.t i : ℝ)) ≤ _ at h
  norm_num at h
  have hm : ∑ i, margin b q₀ T i = (2201/20:ℝ)*(gamma q₀ T * mass b) := by
    rw [D.sum_margin, D.gamma_mass]; ring
  rw [show (1/20:ℝ)*mass b*log q₀/T = 500*(gamma q₀ T*mass b) by
    rw [D.gamma_mass]; ring]
  linarith only [h, D.sum_h, D.rounding, D.rup, hm, D.large, D.rpos]

/-- Reserving candidates to complete all active and terminal spines. -/
theorem budget : log (2*exp T) + 16*T*(∑ i, (D.t i : ℝ)) ≤ log D.X₀.card := by
  have ht := D.Tpos
  have hr := D.hr
  have hT := D.hT
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hL := D.large
  rw [D.gamma_mass, div_right_comm, le_div_iff₀ ht] at hL
  have hm := (le_div_iff₀ ht).mp D.sum_t
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith [D.log_size, D.hN, mul_le_mul_of_nonneg_left h2 D.rpos.le,
    mul_le_mul_of_nonneg_right hr ht.le]

end Data

/-- A fixed-colour counterexample after padding. The additional colours
have target one. For the original colours only closeness to K is needed. -/
theorem exists_of_counterexample (hw : W.Nonempty) (ha : Avoid χ W b)
    (hn : NoBook χ W b q₀ T) (hr : (100:ℝ) ≤ r)
    (hq : 2 ≤ q₀) (hqr : q₀ ≤ r) (hT : (r:ℝ) ≤ T) (hTmax : T ≤ (r:ℝ)^2)
    (hK : (r:ℝ)^1000 ≤ K)
    (hb : ∀ i, b i = 1 ∨ ((99/100:ℝ)*K ≤ b i ∧ b i ≤ K))
    (hlow : (99/100:ℝ)*q₀*K ≤ mass b)
    (hhigh : (mass b:ℝ) ≤ 101/100*q₀*K)
    (hN : (88/100:ℝ)*mass b*log q₀ ≤ log W.card)
    (hqq : (q₀:ℝ)^2 ≤ r)
    (hscale : 1000000 * T^2 * Real.log (r:ℝ) ≤ (r:ℝ)^3) :
    Nonempty (Data χ W b q₀ K T) := by
  have hr0 : (0:ℝ) < r := by linarith
  have hr1 : (1:ℝ) ≤ r := by linarith
  have ht : 0 < T := by linarith
  have hq2 : (2:ℝ) ≤ q₀ := by exact_mod_cast hq
  have hl : 3/5 ≤ log (q₀:ℝ) := by
    linarith [log_two_gt_d9, log_le_log (by norm_num) hq2]
  have hl0 : 0 < log (q₀:ℝ) := by linarith
  have hk : (1:ℝ) ≤ K := (one_le_pow₀ hr1).trans hK
  have hBK : 198/100 * (K:ℝ) ≤ mass b := by
    linarith [mul_le_mul_of_nonneg_right hq2 (Nat.cast_nonneg (α := ℝ) K)]
  have hB : (0:ℝ) < mass b := by linarith
  have hW : (0:ℝ) < W.card := by exact_mod_cast hw.card_pos
  have hγ : 0 < gamma q₀ T := by unfold gamma; positivity
  have hu : 0 < stepSize b q₀ T := by unfold stepSize; positivity
  have heq : gamma q₀ T * mass b = 20 * r * stepSize b q₀ T := by
    unfold stepSize
    rw [mul_div_cancel₀ _ (by positivity : (20:ℝ) * r ≠ 0)]
  have hlarge : (r:ℝ) ≤ gamma q₀ T * mass b / 20 := by
    have hr3 : (1000000:ℝ) ≤ (r:ℝ)^3 := by
      exact (by norm_num : (1000000:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hr 3)
    have hrt : 1000000 * ((r:ℝ)*T) ≤ (K:ℝ) := by
      calc
        _ ≤ (r:ℝ)^3 * (r * (r:ℝ)^2) := by gcongr
        _ = (r:ℝ)^6 := by ring
        _ ≤ _ := (pow_le_pow_right₀ hr1 (by decide : 6 ≤ 1000)).trans hK
    rw [gamma, div_mul_eq_mul_div, div_right_comm, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl hB.le]
  have herr : (mass b : ℝ)/W.card ≤ r * stepSize b q₀ T := by
    have h2 : (mass b : ℝ)/W.card ≤ 2 := by
      rw [div_le_iff₀ hW]
      linarith [log_le_sub_one_of_pos hW, mul_le_mul_of_nonneg_left hl hB.le]
    linarith
  have hf (i : Fin r) : (b i : ℝ) / mass b ≤ 51 / 100 := by
    have hi : (b i : ℝ) ≤ K := by
      rcases hb i with h | h
      · simpa only [h, Nat.cast_one] using hk
      · exact_mod_cast h.2
    rw [div_le_iff₀ hB]
    linarith
  have hmass : ∑ i, (b i : ℝ) = mass b := by simp [mass]
  obtain ⟨X, hX, hne, hs, h, hh⟩ := rounded_class hw hW hB.le hu hγ.le hmass
    (fun _ hx => degree_sum χ hx)
    (fun _ hx i => (degree_deficit hn (targets_pos hw ha i) hB hx).le) heq herr
  exact ⟨X, h, hX, hne, hs, hh, ha, hn, hr0, ht, hl0, hγ, hB, hf, herr,
    hlarge, hr, hq, hqr, hT, hTmax, hK, hb, hlow, hhigh, hN, hqq, hscale⟩

end MR.SmallProfile
end
end

/-! # SmallEstimates -/
section
/-! Sharp falling-factorial and page estimates with a fixed number of real
colours and additional colours of target one. -/
noncomputable section
namespace MR.SmallProfile
open Real Finset Lengths Maximum

/-- Keep the length-dependent coefficient of the number of undrawn vertices.
An active colour pays at most `(t+v)/b` per vertex. -/
theorem exponent_bound {b B d v : ℝ} (hb : 0 < b) (hB : 0 < B) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hsmall : d + v ≤ b / 2)
    {j t : ℕ} (hjt : j ≤ t)
    (ht : d + v ≤ (1 - b/B) * ((t : ℝ) - 1) / 2) :
    exponent b B d j ≤ -((t : ℝ) * v / b) +
      (((t : ℝ) + v) / b) * ((t : ℝ) - j) := by
  have hp : 0 < b - d := by linarith
  have hj : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hj0 := Nat.cast_nonneg (α := ℝ) j
  have hgap : 0 ≤ (t : ℝ) - j := sub_nonneg.mpr hj
  have hdiff : d - (1 - b/B) * ((j : ℝ) - 1) / 2 ≤ ((t : ℝ) - j) / 2 - v := by
    linarith [mul_nonneg (div_nonneg hb.le hB.le) hgap]
  have ha : (j : ℝ) * (((t : ℝ) - j) / 2) / (b-d) ≤
      (t : ℝ) * ((t : ℝ) - j) / b := by
    calc
      _ ≤ (t : ℝ) * (((t : ℝ) - j) / 2) / (b/2) := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hj (by positivity))
          (by positivity) (by linarith)
      _ = _ := by ring
  have hc : (j : ℝ) * v / b ≤ (j : ℝ) * v / (b-d) :=
    div_le_div_of_nonneg_left (mul_nonneg hj0 hv) hp (by linarith)
  calc
    exponent b B d j ≤ (j : ℝ) * (((t : ℝ) - j) / 2 - v) / (b-d) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hj0) hp.le
    _ ≤ (t : ℝ) * ((t : ℝ) - j) / b - (j : ℝ) * v / b := by
      rw [mul_sub, sub_div]
      exact sub_le_sub ha hc
    _ = _ := by ring

/-- The sharp page envelope includes both the empty and complete spines. -/
theorem factorial_bound {b B j t : ℕ} {N ρ d v C : ℝ} (hN : 0 ≤ N)
    (hb : 0 < b) (hbB : b < B) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ht : t = prescribedLength b B d v) (hta : t ≤ b) (hjt : j ≤ t)
    (hC : (t : ℝ) + v ≤ C * b) :
    let p := exp ρ * ((b : ℝ) - d) / B
    N * exp (ρ * j) * (b.descFactorial j : ℝ) / (B.descFactorial j : ℝ) ≤
      N * p^t * exp (-((t : ℝ) * v / b)) * (exp C / p)^(t-j) := by
  intro p
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hB : (0 : ℝ) < B := by exact_mod_cast (lt_trans hb hbB)
  obtain ⟨hmin, hsmall⟩ := active_bounds hbB ht hta
  have hbd : 0 < (b : ℝ) - d := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hf : 0 < (B.descFactorial j : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr ((hjt.trans hta).trans hbB.le)
  have hjt' : (j : ℝ) ≤ t := by exact_mod_cast hjt
  have hprod := factorial_product hb hbB.le hbd j (hjt.trans hta)
  have he := exponent_bound hbr hB hd hv hsmall hjt hmin
  have hle := (div_le_iff₀ hbr).mpr hC
  have he' : exponent b B d j ≤ -((t : ℝ) * v / b) + C * ((t : ℝ) - j) :=
    he.trans (add_le_add_right (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hjt')) _)
  rw [mul_comm ρ (j : ℝ), exp_natCast_mul]
  calc
    _ = (N * exp ρ ^ j / ((B.descFactorial j : ℝ) * (B : ℝ)^j)) *
        ((b.descFactorial j : ℝ) * (B : ℝ)^j) := by field_simp
    _ ≤ (N * exp ρ ^ j / ((B.descFactorial j : ℝ) * (B : ℝ)^j)) *
        ((B.descFactorial j : ℝ) * ((b : ℝ) - d)^j * exp (exponent b B d j)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = N * p^j * exp (exponent b B d j) := by
      unfold p
      rw [div_pow, mul_pow]
      field_simp
    _ ≤ N * p^j * exp (-((t : ℝ) * v / b) + C * ((t : ℝ) - j)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he') (by positivity)
    _ = _ := by
      have hpt : p^t = p^j * p^(t-j) := by rw [← pow_add, Nat.add_sub_of_le hjt]
      rw [exp_add, mul_comm C, ← Nat.cast_sub hjt, exp_natCast_mul, div_pow (exp C) p, hpt]
      field_simp

namespace Data

variable {r K : ℕ} {χ : ℕ → ℕ → Fin r} {W : Finset ℕ}
  {b : Fin r → ℕ} {q₀ : ℕ} {T : ℝ} {i : Fin r} (D : Data χ W b q₀ K T)

include D

/-- A colour of target one always hits the terminal cap. -/
theorem active_real (hi : D.t i ≤ b i) : b i ≠ 1 := by
  have ht : (D.t i : ℝ) ≤ b i := by exact_mod_cast hi
  intro h
  rw [h, Nat.cast_one] at ht
  linarith [(D.active hi).2, D.upos]

theorem active_size (hi : D.t i ≤ b i) : 99/100 * (K:ℝ) ≤ b i :=
  ((D.hb i).resolve_left (D.active_real hi)).1

theorem log_lower : (1:ℝ)/2 ≤ log q₀ := by
  have hq : (2:ℝ) ≤ q₀ := by exact_mod_cast D.hq
  exact le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hq)

/-- The total unrounded allowance is small compared to a real colour,
since the padding guarantees `q₀ log q₀ ≤ T`. -/
theorem allowance : gamma q₀ T * mass b ≤ (101/1000000:ℝ) * K := by
  have hlog := Real.log_le_self (Nat.cast_nonneg (α := ℝ) q₀)
  have ht : log (q₀:ℝ) * q₀ ≤ T := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (by rw [← sq]; exact D.hqq.trans D.hT)
  have h := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) K)
  have hp := D.Tpos
  rw [gamma, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left D.hhigh D.logpos.le]

theorem deficit_upper (i : Fin r) : D.h i ≤ (K:ℝ)/8000 := by
  have hs : D.h i ≤ ∑ j, D.h j := single_le_sum (s := univ)
    (fun j _ => (D.hpos j).le) (mem_univ i)
  linarith [D.sum_h, D.rounding, D.rup, D.allowance, Nat.cast_nonneg (α := ℝ) K]

theorem margin_upper (i : Fin r) : margin b q₀ T i ≤ (12/10000:ℝ) * K := by
  have hu : stepSize b q₀ T ≤ (K:ℝ)/100000 := by
    have hr : (1:ℝ) ≤ r := by linarith [D.hr]
    linarith [le_mul_of_one_le_left D.upos.le hr, D.rup, D.allowance,
      Nat.cast_nonneg (α := ℝ) K]
  have hq : 10 * (q₀:ℝ) ≤ r := by
    nlinarith [D.hqq, D.hr, sq_nonneg ((q₀:ℝ)-10)]
  have ht : 10 * log (q₀:ℝ) ≤ T := by
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) q₀), D.hT]
  have hb : (b i : ℝ) ≤ K := by exact_mod_cast D.b_le i
  have hp := D.Tpos
  unfold margin
  apply le_trans (add_le_add_right hu _)
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul ht hb (by positivity) hp.le, mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) K)]

/-- The two units of integer rounding and the margin both fit inside
the one-percent length budget. -/
theorem short (hi : D.t i ≤ b i) : (D.t i : ℝ) + margin b q₀ T i ≤ 1/100 * (b i : ℝ) := by
  have hr : (1:ℝ) ≤ r := by linarith [D.hr]
  have hk : (10000:ℝ) ≤ K := calc
    _ = (100:ℝ)^2 := by norm_num
    _ ≤ (r:ℝ)^2 := pow_le_pow_left₀ (by norm_num) D.hr _
    _ ≤ (r:ℝ)^1000 := pow_le_pow_right₀ hr (by norm_num)
    _ ≤ _ := D.hK
  have hden : 0 < 1 - (b i : ℝ) / mass b := by linarith [D.fraction i]
  have hp : 0 ≤ 2 * (D.h i + margin b q₀ T i) :=
    mul_nonneg (by norm_num) (add_nonneg (D.hpos i).le (D.margin_pos i).le)
  have hceil := Nat.ceil_lt_add_one (div_nonneg hp hden.le)
  have hdiv := div_le_div_of_nonneg_left hp (by norm_num : (0:ℝ) < 49/100)
    (show 49/100 ≤ 1 - (b i : ℝ) / mass b by linarith [D.fraction i])
  unfold t prescribedLength
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_min]
  refine (add_le_add_left (add_le_add_right (min_le_right _ _) _) _).trans ?_
  linarith [D.deficit_upper i, D.margin_upper i, D.active_size hi]

/-- The profile density is at least `1 / (1.04 q₀)`. -/
theorem density_lower (hi : D.t i ≤ b i) :
    1 / ((104/100:ℝ) * q₀) ≤ D.p i := by
  have hq : (2:ℝ) ≤ q₀ := by exact_mod_cast D.hq
  have hqp : (0:ℝ) < q₀ := by linarith
  have hgap : (98/100:ℝ)*K ≤ (b i:ℝ) - D.h i := by
    linarith [D.active_size hi, D.deficit_upper i, Nat.cast_nonneg (α := ℝ) K]
  have hp := hgap.trans (le_mul_of_one_le_left (le_trans (by positivity) hgap)
    (Real.one_le_exp D.γpos.le))
  unfold p
  rw [div_le_div_iff₀ (by positivity) D.Bpos]
  linarith [mul_le_mul_of_nonneg_right hp hqp.le, D.hhigh,
    mul_nonneg hqp.le (Nat.cast_nonneg (α := ℝ) K)]

theorem logM_upper (hi : D.t i ≤ b i) : log (D.M i) ≤ 11/10 * log q₀ := by
  have hq : (2:ℝ) ≤ q₀ := by exact_mod_cast D.hq
  have hqp : (0:ℝ) < q₀ := by linarith
  have h := Real.log_le_log (by positivity) (D.density_lower hi)
  rw [one_div, log_inv, log_mul (by norm_num) hqp.ne'] at h
  rw [M, log_div (exp_pos _).ne' (D.ppos i hi).ne', log_exp]
  linarith [D.log_lower, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 104/100)]

theorem logM_large (hi : D.t i ≤ b i) : log (D.M i) ≤ 4 * log r := by
  have hq : (2:ℝ) ≤ q₀ := by exact_mod_cast D.hq
  have h := Real.log_le_log (by linarith : (0:ℝ) < q₀) (by exact_mod_cast D.hqr : (q₀:ℝ) ≤ r)
  linarith [D.logpos, D.logM_upper hi]

theorem charge_margin (hi : D.t i ≤ b i) :
    1 / (100 * T) * b i * log (D.M i) ≤ margin b q₀ T i := by
  have hT := D.Tpos
  have hu := D.upos
  unfold margin
  apply le_trans _ (le_add_of_nonneg_right hu.le)
  calc
    _ ≤ 1 / (100 * T) * b i * (11/10 * log q₀) :=
      mul_le_mul_of_nonneg_left (D.logM_upper hi) (by positivity)
    _ = _ := by ring

/-- The margin proportional to the actual target supplies a lower bound
of order `K/T²`. -/
theorem a_quadratic (hi : D.t i ≤ b i) : (K:ℝ) / (25000*T^2) ≤ D.a i := by
  have hb : (0:ℝ) < b i := by exact_mod_cast D.bpos i
  have ht := D.Tpos
  have hv : (b i:ℝ) / (200*T) ≤ margin b q₀ T i := by
    unfold margin
    apply le_trans _ (le_add_of_nonneg_right D.upos.le)
    field_simp
    linarith [D.log_lower]
  have hc := (active_bounds (d := D.h i) (v := margin b q₀ T i) (D.b_lt i)
    (show D.t i = _ from rfl) hi).1
  have ht1 : (1:ℝ) ≤ D.t i := by exact_mod_cast D.tpos i
  have hnn := mul_nonneg (div_nonneg hb.le D.Bpos.le) (sub_nonneg.mpr ht1)
  have hlen : 2 * ((b i:ℝ) / (200*T)) ≤ D.t i := by
    linarith [D.hpos i]
  calc
    _ ≤ (2 * ((b i:ℝ) / (200*T))) * ((b i:ℝ) / (200*T)) / b i := by
      field_simp
      linarith [D.active_size hi, Nat.cast_nonneg (α := ℝ) K]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hlen hv (by positivity)
      (Nat.cast_nonneg (D.t i))) hb.le

theorem a_large (hi : D.t i ≤ b i) :
    12 * log (r:ℝ) * ((K:ℝ) / (r:ℝ)^3) ≤ D.a i := by
  have hr := D.rpos
  have ht := D.Tpos
  apply le_trans _ (D.a_quadratic hi)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right D.hscale (Nat.cast_nonneg (α := ℝ) K),
    show 0 ≤ (K:ℝ) * (r:ℝ)^3 from by positivity]

/-- All lengths, including zero, are bounded by the same page budget. -/
theorem target_bound (hi : D.t i ≤ b i) {j : ℕ} (hj : j ≤ D.t i) :
    target W b q₀ T i j ≤ D.q i * D.M i ^ (D.t i - j) := by
  rw [q, ite_eq_left hi]
  exact MR.SmallProfile.factorial_bound D.Wpos.le (D.bpos i) (D.b_lt i) (D.hpos i).le
    (D.margin_pos i).le rfl hi hj (D.short hi)

theorem goal (i : Fin r) (hi : D.t i ≤ b i) : target W b q₀ T i (D.t i) ≤ D.q i := by
  simpa using D.target_bound hi (le_refl _)

theorem page_upper (i : Fin r) (A : Finset ℕ) (hi : D.t i ≤ b i) (hs : A ⊆ D.X₀)
    (hm : Mono χ i A) (hj : A.card ≤ D.t i) :
    ((common χ W i A).card : ℝ) ≤ D.q i * D.M i ^ (D.t i - A.card) := by
  refine le_trans ?_ (D.target_bound hi hj)
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h, target, common]
  · by_contra! hn
    exact D.noBook ⟨i, A, _, common_pages (hs.trans D.subset) hm,
      h.card_pos, hj.trans hi, hn.le⟩

theorem initial_height (i : Fin r) (hi : D.t i ≤ b i) :
    log ((W.card : ℝ) * D.p i ^ D.t i / D.q i) = D.a i := by
  have h := mul_pos D.Wpos (pow_pos (D.ppos i hi) (D.t i))
  rw [q, ite_eq_left hi, ← div_div, div_self h.ne', one_div, ← exp_neg, neg_neg, log_exp]

/-- Upper bound on the height of a partial spine. The zero page count is
covered by the convention log 0 = 0. -/
theorem height_upper (i : Fin r) (A : Finset ℕ) (hi : D.t i ≤ b i) (hs : A ⊆ D.X₀)
    (hm : Mono χ i A) (hj : A.card ≤ D.t i) :
    log (((common χ W i A).card : ℝ)/D.q i) ≤
      ((D.t i - A.card : ℕ) : ℝ) * log (D.M i) := by
  have hh : ((common χ W i A).card : ℝ) / D.q i ≤ D.M i ^ (D.t i - A.card) := by
    rw [div_le_iff₀ (D.qpos i), mul_comm]
    exact D.page_upper i A hi hs hm hj
  rcases (div_nonneg (Nat.cast_nonneg (α := ℝ) (common χ W i A).card) (D.qpos i).le).eq_or_lt
      with h | h
  · rw [← h, log_zero]
    exact mul_nonneg (by positivity) (D.logM_nonneg hi)
  · simpa only [log_pow] using Real.log_le_log h hh

end Data
end MR.SmallProfile
end
end

/-! # SmallBridge -/
section
/-! ## The page model associated to a common degree profile -/
noncomputable section
namespace MR.SmallProfile.Data
open Real Finset Maximum
variable {r K : ℕ} {χ : ℕ → ℕ → Fin r} {W : Finset ℕ} {b : Fin r → ℕ}
  {q₀ : ℕ} {lam : ℝ} (D : Data χ W b q₀ K (lam * r))

def params (hl : 1 ≤ lam) : Model.Params r where
  χ := χ
  W := W
  X₀ := D.X₀
  b := b
  t := D.t
  T := lam * r
  q := D.q
  a := D.a
  qpos i _ := D.qpos i
  apos i _ := D.apos i
  aw i hi := by
    have hr : (1:ℝ) ≤ r := by
      exact_mod_cast (show 1 ≤ r from Fin.pos i)
    have ht : (1:ℝ) ≤ lam * r := one_le_mul_of_one_le_of_one_le hl hr
    exact (D.a_upper hi).trans (by
      nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (D.t i))])

theorem M_one {i : Fin r} (hi : D.t i ≤ b i) : 1 ≤ D.M i :=
  (one_le_div (D.ppos i hi)).mpr ((D.p_le_one hi).trans (one_le_exp (by norm_num)))

theorem M_four {i : Fin r} (hi : D.t i ≤ b i) (h : log (D.M i) ≤ 4 * log r) :
    D.M i ≤ (r : ℝ)^4 := by
  have hr := D.rpos
  rw [← Real.log_le_log_iff (D.Mpos hi) (by positivity), log_pow]
  norm_num
  exact h

theorem pay (hl : 1 ≤ lam)
    (i : Fin r) (hi : D.t i ≤ b i) :
    weight (D.params hl).data i / D.a i * log (D.M i) ≤
       800 * lam^2 * (r : ℝ)^2 := by
  have ht : (0:ℝ) < D.t i := by exact_mod_cast D.tpos i
  have hb : (0:ℝ) < b i := by exact_mod_cast D.bpos i
  have hl' : 0 < lam := by linarith
  have h := Scale.charge hb ht (D.margin_pos i) (show 0 < 1/(100*(lam * r)) from by have := D.rpos; positivity) (show (0:ℝ) < 1 by norm_num)
    (mul_nonneg hl'.le D.rpos.le) rfl (show D.a i = (D.t i:ℝ) * margin b q₀ (lam*r) i / b i from rfl)
    (L := log (D.M i)) (by rw [div_one]; exact D.charge_margin hi)
  refine h.trans (le_of_eq ?_)
  rw [one_div, div_inv_eq_mul]
  ring

/-- Running the maximisation and returning the book to its original
target, including its precise normalisation. -/
theorem impossible (hχ : SymmetricColour χ) (hr : (100 : ℝ) ≤ r) (hl : 1 ≤ lam)
    (hm : ∀ i, D.t i ≤ b i → log (D.M i) ≤ 4 * log r)
    (hbudget : log (2 * exp (lam * r)) + 16 * (lam * r) * (∑ i, (D.t i : ℝ)) ≤
      log D.X₀.card)
    (hn : (D.params hl).Numerics K)
    (hin : Bounds (D.params hl).data → Selection.KernelInput (D.params hl).data K lam)
    (hs : Selection.Statement r K lam) : False := by
  let p := D.params hl
  have ht : 0 < lam * (r : ℝ) := mul_pos (by linarith) D.rpos
  obtain ⟨hlt,hc⟩ := Profile.Data.log_cost hr hl
  have hi' : ∀ i, p.data.t i ≤ b i →
      1 ≤ p.pageModel.scale i (Page.height (p.pageModel.q i) (W.card * D.p i ^ D.t i)) := by
    intro i ha
    change p.t i ≤ p.b i at ha
    rw [Model.Params.scale_eq ha, Model.Params.q_eq ha, Page.height]
    change 1 ≤ Scale.f (D.a i) _ (log (_ / D.q i))
    rw [D.initial_height i ha, Scale.linear (D.apos i) (p.aw i ha) le_rfl, div_self (D.apos i).ne']
  have hcap : ∀ i A, p.data.t i ≤ b i → A ⊆ D.X₀ → Mono χ i A → A.card < D.t i →
      p.pageModel.scale i (Page.height (p.pageModel.q i) (common χ W i A).card) ≤ 2 := by
    intro i A ha hA hc' hj
    change p.t i ≤ p.b i at ha
    rw [Model.Params.scale_eq ha, Model.Params.q_eq ha, Page.height]
    have ht' : (0:ℝ) < D.t i := by exact_mod_cast D.tpos i
    refine (Scale.cap_lt_two (D.apos i) (p.aw i ha) rfl ht' hlt ?_).le
    exact (D.height_upper i A ha hA hc' hj.le).trans
      (mul_le_mul (by exact_mod_cast Nat.sub_le (D.t i) A.card) (hm i ha)
        (D.logM_nonneg ha) ht'.le)
  have hgoal : ∀ i, p.data.t i ≤ b i → target W b q₀ (lam*r) i (D.t i) ≤ p.pageModel.q i := by
    intro i ha
    change p.t i ≤ p.b i at ha
    rw [Model.Params.q_eq ha]
    exact D.goal i ha
  have hbnd : Bounds p.data :=
    ⟨hχ, by exact_mod_cast D.rpos, ht, hc, D.tpos, D.nonempty, hbudget,
      p.pageModel.initial D.nonempty (D.nonempty.mono D.subset) D.ppos D.degree_lower hi',
      fun _ _ hf => p.pageModel.cap hcap hf,
      fun _ _ hf _ hS hne => p.pageModel.restrict hf hS hne⟩
  have hext := Selection.localEstimates hs (hin hbnd) (p.loss hn)
  obtain ⟨i,A,P,hp,heq,hpos,hb,ho⟩ := exists_book hbnd hext D.subset D.avoid
    (p.pageModel.last_draw hgoal)
  apply D.noBook
  refine ⟨i,A,P,hp,hpos,hb,?_⟩
  rw [heq]
  exact ho

end MR.SmallProfile.Data
end
end

/-! # SmallRange -/
section
/-! ## Fixed colours using the selection proposition in higher dimension -/

noncomputable section
namespace MR
open Finset Real

theorem padded_of_selection {q r K : ℕ} {lam : ℝ}
    (hl : 1 ≤ lam) (hq : 2 ≤ q) (hqr : q ≤ r) (hqq : (q:ℝ)^2 ≤ r)
    (hr : (100 : ℝ) ≤ r) (hscale : 1000000 * (lam * r)^2 * log r ≤ (r:ℝ)^3)
    (ht : 8 * (lam * r) ≤ (r:ℝ)^2) (hk : (r:ℝ)^1000 ≤ K)
    (hsel : Selection.Statement r K lam) :
    Padding.PaddedBook q r K (SmallProfile.gamma q (lam * r)) := by
  intro χ hχ W b hw _ hb ha hcases hlo hhi hN
  by_contra hno
  have hr' : (1:ℝ) ≤ r := by linarith
  have hT : (r:ℝ) ≤ lam * r := le_mul_of_one_le_left (by positivity) hl
  obtain ⟨D⟩ := SmallProfile.exists_of_counterexample hw ha hno hr hq hqr hT
    (by linarith) hk (fun i => (hcases i).imp_right fun h => ⟨h,hb i⟩) hlo hhi hN hqq hscale
  let p := D.params hl
  have hm : ∀ i, D.t i ≤ b i → log (D.M i) ≤ 4 * log r :=
    fun _ hi => D.logM_large hi
  have hk230 : (r:ℝ)^230 ≤ K := (pow_le_pow_right₀ hr' (by decide : 230 ≤ 1000)).trans hk
  have hn : p.Numerics (K : ℝ) := p.numerics (by linarith) hk230 ht
    (fun i hi => by exact_mod_cast (show D.t i ≤ K from hi.trans (hb i)))
    (fun i hi => D.a_large hi) hm
    (fun i hi A hA hmo hj => D.page_upper i A hi hA hmo hj.le)
  have cmp : Stability.Comparison p lam :=
    ⟨D.M, hχ, fun _ hi => D.M_one hi, fun i hi => D.M_four hi (hm i hi), D.pay hl,
      fun i hi A hA hmo hj => D.page_upper i A hi hA hmo hj⟩
  have num : Kernel.Parameters p.data K lam := ⟨hr,hk,hl,rfl,ht⟩
  exact D.impossible hχ hr hl hm D.budget hn
    (fun hbd => Kernel.kernelInput num hbd (fun _ _ hf hu => Stability.localData hn cmp hf hu)) hsel

theorem small_of_selection (h : Selection.AsymptoticStatement) (r₀ : ℕ) :
    SmallColours r₀ := by
  apply Padding.small
  intro q hq _
  obtain ⟨lam,hl,hs⟩ := h
  obtain ⟨s,_,hsel⟩ := hs lam le_rfl
  obtain ⟨n,_,_,hn⟩ := large_parameters lam hl
  let r := max (max n s) (q^2)
  have hnr : n ≤ r := le_trans (le_max_left n s) (le_max_left _ _)
  have hsr : s ≤ r := le_trans (le_max_right n s) (le_max_left _ _)
  have hq2 : q^2 ≤ r := le_max_right _ _
  have hqr : q ≤ r := le_trans (by nlinarith) hq2
  obtain ⟨hr,hs200,_,he2,ht,hk₀⟩ := hn r hnr
  have hl' : 0 < lam := by linarith
  have hr' : (0:ℝ) < r := by linarith
  have hscale : 1000000 * (lam * r)^2 * log r ≤ (r:ℝ)^3 := by
    have haux : 1000000 * lam^2 * log r ≤ (r:ℝ) := by
      field_simp at he2
      linarith only [he2,hr']
    linarith only [mul_le_mul_of_nonneg_right haux (sq_nonneg (r:ℝ))]
  obtain ⟨k,hk⟩ := exists_nat_ge (Selection.threshold r lam)
  refine ⟨r,SmallProfile.gamma q (lam*r),hqr,?_,k,?_⟩
  · have hlog := Real.log_pos (by exact_mod_cast hq : (1:ℝ) < q)
    unfold SmallProfile.gamma
    positivity
  · intro K hK
    have hlower := hk.trans (show (k:ℝ) ≤ K by exact_mod_cast hK)
    exact padded_of_selection hl hq hqr (by exact_mod_cast hq2) hr hscale ht
      (hk₀.trans hlower) (hsel r hsr K hlower)

end MR
end
end

/-! # Finite -/
section
/-! # Finite colourings and cliques of exactly the prescribed size -/

namespace MR
open Finset

/-- Transfer the threshold to finite colourings with an exact k-clique. -/
theorem finite_of_main (h : MainStatement) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, (n : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-c * k * Real.log r) ∧
        ∀ χ : Fin n → Fin n → Fin r, (∀ x y, χ x y = χ y x) →
          ∃ (i : Fin r) (Q : Finset (Fin n)), Q.card = k ∧
            ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i := by
  obtain ⟨c, hc, hr⟩ := h
  refine ⟨c, hc, fun r hr₂ => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hr r hr₂
  refine ⟨max 1 k₀, fun k hk => ?_⟩
  obtain ⟨hk1, hk'⟩ := max_le_iff.mp hk
  exact ⟨ramsey r k, hk₀ k hk', (ramsey_finite_spec hr₂ hk1).1⟩

end MR
end

/-! # Result -/
section
/-! ## Unconditional statements -/

namespace MR

/-- Theorem 1.2, for the least forcing order. -/
theorem ramsey_bound : MainStatement :=
  main_of_selection selection_theorem (small_of_selection selection_theorem)

/-- The fixed-r assertion of Morris, with an absolute positive saving. -/
theorem morris : MorrisStatement := morris_of_main ramsey_bound

theorem root_limsup :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →
      Filter.limsup (fun k : ℕ => (ramsey r k : ℝ) ^ (1 / (k:ℝ))) Filter.atTop ≤
        (r:ℝ)^((r:ℝ)-c) := by
  obtain ⟨c,hc,h⟩ := ramsey_bound
  exact ⟨c,hc,fun r hr => root_rate hr (h r hr)⟩

end MR

/-- The same assertion in elementary finite terms, with no project
definitions or additional hypotheses in the statement. -/
theorem multicolour_ramsey :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ n : ℕ, (n : ℝ) ≤ (r : ℝ) ^ (r * k) * Real.exp (-c * k * Real.log r) ∧
        ∀ χ : Fin n → Fin n → Fin r, (∀ x y, χ x y = χ y x) →
          ∃ (i : Fin r) (Q : Finset (Fin n)), Q.card = k ∧
            ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i :=
  MR.finite_of_main MR.ramsey_bound
end

namespace MR
open Real

/-- Theorem 1.2 with the explicit threshold from (2.2). For each fixed
admissible λ, a single positive saving works for all colour counts. -/
theorem ramsey_bound_explicit (lam : ℝ) (hl : Frequency.lambdaMin ≤ lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, 2 ≤ r →
      ∃ k₀ : ℕ, (r₀ ≤ r → k₀ = 1 + ⌈Selection.threshold r lam⌉₊) ∧
        ∀ k : ℕ, k₀ ≤ k → (ramsey r k : ℝ) ≤ (r : ℝ)^(((r : ℝ) - c) * k) := by
  obtain ⟨d, hd, hsmall⟩ := ramsey_bound
  obtain ⟨s, hs, hbook⟩ := proposition_2_1 lam hl
  have hl1 := (Frequency.lambda_bounds hl).1
  let η := 1 / (100 * lam)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let r₀ := max s ⌈exp 2⌉₊
  refine ⟨min d η, lt_min hd hη, r₀, hs.trans (le_max_left _ _), ?_⟩
  intro r hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have weaken (k : ℕ) (a : ℝ) (ha : min d η ≤ a)
      (h : (ramsey r k : ℝ) ≤ (r : ℝ)^(r*k) * exp (-a * k * log r)) :
      (ramsey r k : ℝ) ≤ (r : ℝ)^(((r : ℝ) - min d η) * k) := by
    rw [exponent_eq hr] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hr1
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ha _) (Nat.cast_nonneg _)))
  by_cases h : r₀ ≤ r
  · obtain ⟨hsr, her⟩ := max_le_iff.mp h
    have hlog : 2 ≤ log (r : ℝ) :=
      (Real.log_exp 2).ge.trans (log_le_log (exp_pos _) (Nat.ceil_le.mp her))
    refine ⟨1 + ⌈Selection.threshold r lam⌉₊, fun _ => rfl, ?_⟩
    rintro (_|K) hk
    · omega
    have ht : Selection.threshold r lam ≤ K := Nat.ceil_le.mp (by omega)
    have hK : 0 < K := by
      have hp : (0 : ℝ) < K := lt_of_lt_of_le (exp_pos _) ht
      exact_mod_cast hp
    apply weaken (K+1) η (min_le_right _ _)
    simpa only [Nat.cast_add, Nat.cast_one] using
      diagonal_of_book hr hlog hη hη' hK (hbook r hsr K ht)
  · obtain ⟨k₀, hk₀⟩ := hsmall r hr
    exact ⟨k₀, fun h' => (h h').elim, fun k hk =>
      weaken k d (min_le_left _ _) (hk₀ k hk)⟩

end MR

namespace MR

/-- The main bound in the notation of Theorem 1.2. -/
theorem theorem_1_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (ramsey r k : ℝ) ≤ (r : ℝ)^(((r : ℝ) - c) * k) ∧
      (r : ℝ)^(((r : ℝ) - c) * k) = (r : ℝ)^(r*k) * Real.exp (-c*k*Real.log r) := by
  obtain ⟨c,hc,h⟩ := ramsey_bound
  refine ⟨c,hc,fun r hr => ?_⟩
  obtain ⟨k₀,hk₀⟩ := h r hr
  exact ⟨k₀,fun k hk => ⟨(hk₀ k hk).trans_eq (exponent_eq hr c k), (exponent_eq hr c k).symm⟩⟩

/-- Conjecture 1.1 (Morris, Conjecture 9.4), now a theorem. -/
theorem conjecture_1_1 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (ramsey r k : ℝ) ≤ (r : ℝ)^(r*k) * Real.exp (-δ*k) := morris

end MR

/-- The two bounds with the same witnesses, minimal forcing order and
the explicit large-colour threshold. Only standard types occur here. -/
theorem multicolour_ramsey_exact :
    ∃ c lam : ℝ, 0 < c ∧ 1 ≤ lam ∧ 0 < c * Real.log 2 ∧
      ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, 2 ≤ r → ∃ k₀ : ℕ, 1 ≤ k₀ ∧
        (r₀ ≤ r → k₀ = 1 + ⌈Real.exp (Real.exp (Real.exp
          (10^8 * lam^2 * (r : ℝ)^3 * Real.log r)))⌉₊) ∧
        ∀ k : ℕ, k₀ ≤ k → ∃ N : ℕ,
          IsLeast {n : ℕ | ∀ χ : Fin n → Fin n → Fin r, (∀ x y, χ x y = χ y x) →
            ∃ (i : Fin r) (Q : Finset (Fin n)), Q.card = k ∧
              ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → χ x y = i} N ∧
          (N : ℝ) ≤ (r : ℝ)^(((r : ℝ) - c) * k) ∧
          (r : ℝ)^(((r : ℝ) - c) * k) = (r : ℝ)^(r*k) * Real.exp (-c*k*Real.log r) ∧
          (N : ℝ) ≤ (r : ℝ)^(r*k) * Real.exp (-(c * Real.log 2)*k) := by
  let lam := MR.Frequency.lambdaMin
  have hl := (MR.Frequency.lambda_bounds (le_refl lam)).1
  obtain ⟨c,hc,r₀,hr₀,h⟩ := MR.ramsey_bound_explicit lam le_rfl
  refine ⟨c,lam,hc,hl,mul_pos hc (Real.log_pos (by norm_num)),r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨k₀,hk₀,hb⟩ := h r hr
  refine ⟨max 1 k₀, le_max_left _ _, fun hr' => ?_, fun k hk => ?_⟩
  · rw [hk₀ hr', max_eq_right (by omega : 1 ≤ 1 + ⌈MR.Selection.threshold r lam⌉₊)]
    rfl
  · obtain ⟨hk1,hk'⟩ := max_le_iff.mp hk
    have he := (MR.exponent_eq hr c k).symm
    refine ⟨MR.ramsey r k,MR.ramsey_finite_spec hr hk1,hb k hk',he,?_⟩
    refine ((hb k hk').trans_eq he).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hlog : Real.log 2 ≤ Real.log r :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hr)
    calc
      -c * k * Real.log r = -(c * Real.log r) * k := by ring
      _ ≤ -(c * Real.log 2) * k := mul_le_mul_of_nonneg_right
        (neg_le_neg (mul_le_mul_of_nonneg_left hlog hc.le)) (by positivity)
