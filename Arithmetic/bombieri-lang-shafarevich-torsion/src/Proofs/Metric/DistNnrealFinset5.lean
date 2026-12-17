module

public import Proofs.Measure.MeasureDistNnrealNeZero
public import Proofs.Finset.FinsetCardSumEq7

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6519
open aux_sym_10020 Finset

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.aux_sym_127 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev aux_sym_5829 (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  auxDef_8489 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem aux_eq_lem_10535 (h : Function.Injective (ν ∘ σ)) (s : K) :
    nnrealDef_183 hM ν ϑ r z σ s = (ϑ • (aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)).aux_sym_366 (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem aux_eq_zero_lem_1766 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : nnrealDef_183 hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem aux_eq_lem_8261 (h : Function.Injective (ν ∘ σ)) : nnrealDef_38 hM ν ϑ r z σ = ϑ ^ 2 * (aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_92 :=
  dite_eq_left h
omit [Fintype ι] in
theorem aux_eq_zero_lem_589 (h : ¬ Function.Injective (ν ∘ σ)) : nnrealDef_38 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem aux_lem_4436 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    aux_sym_6129 u (nnrealDef_183 hM ν ϑ r z σ s) = -(r * ϑ) * u.aux_sym_181 + ϑ * aux_sym_6129 u ((aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)) := by
  rw [aux_eq_lem_10535 hM h, aux_sym_6440.aux_eq_lem_12527, eq_of_nnreal_lem_359, add_comm]

omit [Fintype ι] in
theorem sum_eq_lem_647 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 = -(r * ϑ) + ϑ * ∑ v, val (aux_sym_5829 ϑ r z σ v) := by
  have : aux_sym_127 (M.Sub Unit) = 1 := hM
  rw [aux_eq_lem_10535 hM h, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, sum_eq_lem_582, this, mul_one, add_comm]

omit [Fintype ι] in
theorem sum_lem_133 (h : Function.Injective (ν ∘ σ)) (s : K) : aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 +
      ϑ * (-(r * ϑ) * ∑ v, val (aux_sym_5829 ϑ r z σ v) + ϑ * aux_sym_2804 ((aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)) ^ 2) := by
  rw [← aux_sym_2604, aux_lem_4436 hM h, aux_sym_876, aux_lem_4436 hM h, sum_eq_lem_582, aux_sym_2604]

omit [Fintype ι] in
theorem aux_lem_29692 (σ : Fin (2 * r) → ι) (s : K) : aux_sym_740 (nnrealDef_183 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [aux_eq_zero_lem_1766 hM h]
    exact aux_lem_21286 (by positivity)
  rw [aux_eq_lem_10535 hM h]
  rcases eq_or_ne ϑ 0 with rfl | aux_sym_4395
  · simpa [aux_sym_10020.zero_smul'] using aux_lem_21286 (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 aux_sym_4395, sub_self, zero_div, aux_eq_lem_6343]
  · rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 aux_sym_4395, aux_eq_lem_9627]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem aux_le_lem_7830 (σ : Fin (2 * r) → ι) (s : K) : aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ≤ r * ϑ :=
  aux_le_lem_1753 hM (by positivity) (aux_lem_29692 hM σ s)

omit [Fintype ι] in
theorem sum_le_lem_415 (h : Function.Injective (ν ∘ σ)) (s : K) :
    aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ^ 2 + nnrealDef_38 hM ν ϑ r z σ ≤ -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 +
      ϑ * ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (sum_le_lem_235 hM h (aux_sym_5829 ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [sum_lem_133 hM h, aux_eq_lem_8261 hM h, aux_lem_4436 hM h, aux_sym_6440.aux_eq_lem_8348, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem dist_le_lem_280 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) s) (nnrealDef_183 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [aux_eq_lem_10535 hM h, aux_eq_lem_10535 hM h', aux_sym_6440.dist_eq_lem_94, aux_sym_10020.aux_sym_9889, mul_comm]
  refine mul_le_mul_of_nonneg_right (dist_le_lem_301 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [aux_sym_5829, Function.update_of_ne hw]

open Classical in
def aux_sym_8494 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem aux_le_lem_2042 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 U) (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) s) - aux_sym_6129 (aux_sym_6440.aux_sym_294 U) (nnrealDef_183 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * aux_sym_8494 ν (Function.update σ v i) + r * ϑ * aux_sym_8494 ν σ := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((aux_le_lem_2120 hm U _).trans (aux_le_lem_7830 hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((aux_le_lem_2120 hm U _).trans
    (aux_le_lem_7830 hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [aux_sym_8494, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (dist_le_lem_5 _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (aux_le_lem_3759 hm U)).trans
      (dist_le_lem_280 hM v i h h' s))
  · rw [aux_eq_zero_lem_1766 hM h', aux_eq_zero_lem_235]; linarith
  · rw [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_235]; linarith
  · rw [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_1766 hM h', aux_eq_zero_lem_235]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem aux_le_lem_5409 (hν : AuxNs96 ν π) : (𝔼 σ : Fin (2 * r) → ι, aux_sym_8494 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (aux_le_lem_4500 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem aux_le_lem_6206 (hν : AuxNs96 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) (ν i)) -
        aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * aux_sym_8494 ν (Function.update σ v i) + r * ϑ * aux_sym_8494 ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => aux_le_lem_2042 hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    aux_eq_lem_14070 (aux_sym_8494 ν) v] at step
  rw [expect_sub_distrib, ← aux_eq_lem_14070 _ v]
  simp only [aux_sym_5829, Function.update_self]
  have := mul_le_mul_of_nonneg_left (aux_le_lem_5409 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def aux_sym_5624 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i))) + nnrealDef_38 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem aux_eq_zero_lem_253 (h : ¬ Function.Injective (ν ∘ σ)) : aux_sym_5624 hM ν ϑ r z σ = 0 := by
  simp [aux_sym_5624, aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_589 hM h, aux_eq_zero_lem_235, aux_eq_zero_lem_2150]

theorem sum_le_lem_381 (aux_sym_4395 : 0 < ϑ) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    aux_sym_5624 hM ν ϑ r z σ ≤ ϑ * ∑ v, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [aux_eq_zero_lem_253 hM h, aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_235]
  have key := sum_le_lem_415 hM (ϑ := ϑ) (z := z) h 0
  have aux_sym_5647 : ∀ i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ 0).aux_sym_181 +
      ϑ * ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i)) := fun i => by
    rw [sum_eq_lem_815 aux_sym_4395 (hz i), sum_eq_lem_647 hM h, sum_eq_lem_647 hM h]
    rfl
  simp only [aux_sym_5624, aux_sym_5647, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem aux_le_lem_2326 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, aux_sym_5624 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sum_le_lem_381 hM aux_sym_4395 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => aux_le_lem_6206 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end aux_sym_4249.aux_sym_1256.AuxNs6519
