module

public import Proofs.Measure.MeasureDistNnrealNeZero2
public import Proofs.Finset.FinsetSumEq24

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
    nnrealDef_183 hM ν ϑ r z σ s = (ϑ • (aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)).aux_sym_366 (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem aux_eq_zero_lem_1766 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : nnrealDef_183 hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem aux_eq_lem_8261 (h : Function.Injective (ν ∘ σ)) :
    nnrealDef_38 hM ν ϑ r z σ = ϑ ^ 2 * (aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_92 := dite_eq_left h

omit [Fintype ι] in
theorem aux_eq_zero_lem_589 (h : ¬ Function.Injective (ν ∘ σ)) : nnrealDef_38 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem aux_lem_4436 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    aux_sym_6129 u (nnrealDef_183 hM ν ϑ r z σ s) =
      -(r * ϑ) * u.aux_sym_181 + ϑ * aux_sym_6129 u ((aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)) := by
  rw [aux_eq_lem_10535 hM h, aux_sym_6440.aux_eq_lem_12527, eq_of_nnreal_lem_359]
  ring

omit [Fintype ι] in
theorem sum_eq_lem_647 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 = -(r * ϑ) + ϑ * ∑ v, val (aux_sym_5829 ϑ r z σ v) := by
  have m : aux_sym_127 (M.Sub Unit) = 1 := hM
  rw [aux_eq_lem_10535 hM h, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, sum_eq_lem_582, m]
  ring

omit [Fintype ι] in
theorem sum_lem_133 (h : Function.Injective (ν ∘ σ)) (s : K) :
    aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 +
        ϑ * (-(r * ϑ) * ∑ v, val (aux_sym_5829 ϑ r z σ v) +
          ϑ * aux_sym_2804 ((aux_decl_235 hM h (aux_sym_5829 ϑ r z σ)).aux_sym_347 (s, 1)) ^ 2) := by
  have m : aux_sym_127 (M.Sub Unit) = 1 := hM
  rw [sum_eq_lem_647 hM h, ← aux_sym_2604 (nnrealDef_183 hM ν ϑ r z σ s), aux_eq_lem_10535 hM h, aux_sym_6440.aux_eq_lem_2540,
    aux_sym_6440.aux_eq_lem_12527, aux_sym_2604, aux_eq_lem_14871, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, sum_eq_lem_582, m]
  ring

omit [Fintype ι] in
theorem aux_lem_29692 (σ : Fin (2 * r) → ι) (s : K) : aux_sym_740 (nnrealDef_183 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [aux_eq_lem_10535 hM h]
    rcases eq_or_ne ϑ 0 with rfl | aux_sym_4395
    · simpa using (aux_lem_21286 le_rfl : aux_sym_740 (0 : M.F) 0)
    have h_step_11649 : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 aux_sym_4395)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [aux_sym_6440.aux_sym_3903, sub_self, aux_sym_6440.aux_sym_10291 aux_sym_4395, zero_div]
      exact aux_eq_lem_6343 hM h _ s
    · rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 aux_sym_4395]
      refine aux_eq_lem_9627 hM h _ s ?_
      rw [lt_div_iff₀ h_step_11649]
      push_cast
      linarith
  · rw [aux_eq_zero_lem_1766 hM h]
    exact aux_lem_21286 (by positivity)

omit [Fintype ι] in
theorem aux_le_lem_7830 (σ : Fin (2 * r) → ι) (s : K) : aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ≤ r * ϑ :=
  aux_le_lem_1753 hM (by positivity) (aux_lem_29692 hM σ s)

omit [Fintype ι] in
theorem sum_le_lem_415 (h : Function.Injective (ν ∘ σ)) (s : K) :
    aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ s) ^ 2 + nnrealDef_38 hM ν ϑ r z σ ≤
      -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ s).aux_sym_181 +
        ϑ * ∑ v, aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (sum_le_lem_235 hM h (aux_sym_5829 ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [sum_lem_133 hM h, aux_eq_lem_8261 hM h, aux_lem_4436 hM h, aux_sym_6440.aux_eq_lem_8348, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem dist_le_lem_280 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) s) (nnrealDef_183 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := dist_le_lem_301 hM h' (aux_sym_5829 ϑ r z (Function.update σ v i)) h (aux_sym_5829 ϑ r z σ) v
    (fun w hw => by simp [aux_sym_5829, Function.update_of_ne hw]) s
  rw [aux_eq_lem_10535 hM h', aux_eq_lem_10535 hM h, aux_sym_6440.dist_eq_lem_94, aux_sym_10020.dist_eq_of_nnreal_lem]
  nlinarith [ϑ.2]

open Classical in
def aux_sym_8494 (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem aux_le_lem_2042 (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 U) (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) s) -
             aux_sym_6129 (aux_sym_6440.aux_sym_294 U) (nnrealDef_183 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * aux_sym_8494 ν (Function.update σ v i) + r * ϑ * aux_sym_8494 ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → aux_sym_8494 ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → aux_sym_8494 ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((aux_le_lem_2120 (L := M.Sub Unit) hM U _).trans
    (aux_le_lem_7830 (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := dist_le_lem_38 (aux_sym_6440.aux_sym_294 U) (0 : M.F) (nnrealDef_183 hM ν ϑ r z (Function.update σ v i) s)
      (nnrealDef_183 hM ν ϑ r z σ s)
    have e := mul_le_mul (aux_le_lem_3759 (L := M.Sub Unit) hM U)
      (dist_le_lem_280 (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [aux_eq_zero_lem_1076, aux_eq_zero_lem_1076] at q
    change _ ≤ aux_sym_2804 (aux_sym_6440.aux_sym_294 U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_235, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [aux_eq_zero_lem_1766 hM h', aux_eq_zero_lem_235, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [aux_eq_zero_lem_1766 hM h', aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_235, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem aux_le_lem_5409 (hν : AuxNs96 ν π) : (𝔼 σ : Fin (2 * r) → ι, aux_sym_8494 ν σ) ≤ 2 * r ^ 2 * π := by
  refine (aux_le_lem_4500 hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem aux_le_lem_6206 (hν : AuxNs96 ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := aux_eq_lem_14070
    (fun σ => aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v)))) v
  simp only [aux_sym_5829, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    aux_le_lem_2042 hM v i (auxDef_8489 ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, aux_eq_lem_14070 (aux_sym_8494 ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (aux_le_lem_5409 (r := r) hν) h0]

def aux_sym_5624 (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  aux_sym_2804 (nnrealDef_183 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i))) + nnrealDef_38 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem aux_eq_zero_lem_253 (h : ¬ Function.Injective (ν ∘ σ)) : aux_sym_5624 hM ν ϑ r z σ = 0 := by
  simp [aux_sym_5624, aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_589 hM h, aux_eq_zero_lem_2150, aux_eq_zero_lem_235]

theorem sum_le_lem_381 (aux_sym_4395 : 0 < ϑ) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    aux_sym_5624 hM ν ϑ r z σ ≤
      ϑ * ∑ v, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (aux_sym_5829 ϑ r z σ v)) (nnrealDef_183 hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := sum_le_lem_415 (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, aux_sym_6129 (z i) (nnrealDef_183 hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (nnrealDef_183 hM ν ϑ r z σ 0).aux_sym_181 +
          ϑ * ∑ v, 𝔼 i, aux_sym_6129 (aux_sym_6440.aux_sym_294 (auxDef_8489 ϑ r (z i) v)) (nnrealDef_183 hM ν ϑ r z σ (ν i)) := by
      simp only [sum_eq_lem_815 (NNReal.coe_pos.2 aux_sym_4395) (hz _), sum_eq_lem_647 hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [aux_sym_5624, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [aux_eq_zero_lem_253 hM h]
    simp [aux_eq_zero_lem_1766 hM h, aux_eq_zero_lem_235]

theorem aux_le_lem_2326 (aux_sym_4395 : 0 < ϑ) (hν : AuxNs96 ν π) (hz : ∀ i, auxDef_4865 (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, aux_sym_5624 hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => sum_le_lem_381 hM aux_sym_4395 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => aux_le_lem_6206 hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end aux_sym_4249.aux_sym_1256.AuxNs6519
