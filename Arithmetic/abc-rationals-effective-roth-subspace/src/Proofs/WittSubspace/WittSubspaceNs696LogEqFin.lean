import Proofs.WittSubspace.WittSubspaceNs696IdealNormIdealPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem log_eq_of_fin_place_lem (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (IsFinPlaceLogFinPlaceNeZeroPred v y : ℝ) * Real.log (finPlaceIdealNormIdealDef v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * finPlaceIdealNormIdealDef v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (finPlaceIdealNormIdealDef v) := Real.log_pos (by linarith [ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v])
  have val_fld_4070 : 0 < finPlaceIdealNormIdealDef v := by linarith [ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v]
  have h_lt_hyp_1372 : 0 < v y := FinitePlace.pos_iff.mpr hy
  have core_arithmetic_eq_lem_15176 : Real.log (v y) = -((m : ℝ) * Real.log (finPlaceIdealNormIdealDef v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul h_lt_hyp_1372.ne' (pow_pos val_fld_4070 m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : IsFinPlaceLogFinPlaceNeZeroPred v y = m := by
    unfold IsFinPlaceLogFinPlaceNeZeroPred
    rw [core_arithmetic_eq_lem_15176, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, core_arithmetic_eq_lem_15176, neg_neg]

theorem witt_subspace_prop_of_inf_place_fin_place_lem_28 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (h_step_hyp_4368 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_eq_hyp_2504 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
  have h_ne_zero_hyp_980 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => witt_subspace_lt_of_fin_place_lem_8 v hx
  have h_step_hyp_21442 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => witt_subspace_le_of_fin_place_lem_20 v (hxi j)) zero_le_one
  have h_nat_deg_hyp_70 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_eq_hyp_2950 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have tensorPower : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (h_eq_hyp_2504 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (h_eq_hyp_2504 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (h_eq_hyp_2504 w i) := by exact_mod_cast hm _
      rw [h_eq_hyp_2950, map_mul, inf_place_eq_lem_16,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (h_eq_hyp_2504 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have coreArithmeticDef_584 : ∀ v ∈ T, -∑ i, (IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v) ≤
      ∑ i, (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)
    have hy0 : L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0 := by
      rw [h_eq_hyp_2950]
      exact mul_ne_zero (h_nat_deg_hyp_70 _) (hT v core_arithmetic_eq_lem_15176 i)
    have hy' : 0 < v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) ≤ v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := by
      rw [h_eq_hyp_2950, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (witt_subspace_le_of_fin_place_lem_20 v (inf_place_fin_place_ne_zero_lem _))
    have h2 := log_eq_of_fin_place_lem v hy0 (witt_subspace_prop_lem_742 (fun j => h_step_hyp_4368 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (h_ne_zero_hyp_980 v).le (h_step_hyp_21442 v)
    linarith
  have matrix_linear_eq_lem_2540 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => tensorPower w
  have schemesCurvesDef_666 := Finset.sum_le_sum coreArithmeticDef_584
  rw [Finset.sum_add_distrib] at matrix_linear_eq_lem_2540
  rw [Finset.sum_neg_distrib] at schemesCurvesDef_666
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have matrix_linear_eq_lem_662 := inf_place_log_mem_of_fin_place_lem L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hx hI hT
  simp only [infPlaceSubmoduleLogDef, WittSubspaceNs1120.infPlaceFinPlaceDef_6]
  rw [e1] at matrix_linear_eq_lem_2540
  linarith

end ExplicitBounds.WittSubspaceNs696
