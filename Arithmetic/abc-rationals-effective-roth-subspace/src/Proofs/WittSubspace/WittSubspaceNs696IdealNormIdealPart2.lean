import Proofs.WittSubspace.WittSubspaceNs696WittSubspaceNs1120
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ideal_norm_ideal_ne_zero_of_fin_place_lem_2 (v : FinitePlace K) : (2 : ℝ) ≤ finPlaceIdealNormIdealDef v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold finPlaceIdealNormIdealDef
  exact_mod_cast h2

theorem witt_subspace_le_of_fin_place_lem_20 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem witt_subspace_prop_lem_742 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem exp_le_of_inf_place_lem_4 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def IsFinPlaceLogFinPlaceNeZeroPred (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v)⌋₊

theorem log_le_of_fin_place_lem_2 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (IsFinPlaceLogFinPlaceNeZeroPred v y : ℝ) * Real.log (finPlaceIdealNormIdealDef v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (finPlaceIdealNormIdealDef v) := Real.log_pos (by linarith [ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold IsFinPlaceLogFinPlaceNeZeroPred
  calc (⌊-Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v)⌋₊ : ℝ) * Real.log (finPlaceIdealNormIdealDef v)
      ≤ -Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v) * Real.log (finPlaceIdealNormIdealDef v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem log_le_of_fin_place_lem_14 (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (finPlaceIdealNormIdealDef v) ≤ (IsFinPlaceLogFinPlaceNeZeroPred v y : ℝ) * Real.log (finPlaceIdealNormIdealDef v) := by
  have hN : 0 < Real.log (finPlaceIdealNormIdealDef v) := Real.log_pos (by linarith [ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v))
  unfold IsFinPlaceLogFinPlaceNeZeroPred
  have h2 : (-Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v) - 1) * Real.log (finPlaceIdealNormIdealDef v) ≤
      (⌊-Real.log (v y) / Real.log (finPlaceIdealNormIdealDef v)⌋₊ : ℝ) * Real.log (finPlaceIdealNormIdealDef v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem witt_subspace_le_of_fin_place_lem_12 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ finPlaceIdealNormIdealDef v ^ (-(IsFinPlaceLogFinPlaceNeZeroPred v y : ℤ)) := by
  have val_fld_4070 : 0 < finPlaceIdealNormIdealDef v := by linarith [ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v]
  have core_arithmetic_eq_lem_15176 : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff core_arithmetic_eq_lem_15176 (zpow_pos val_fld_4070 _), Real.log_zpow]
  have := log_le_of_fin_place_lem_2 v hy hy1
  push_cast
  linarith

theorem witt_subspace_eq_of_inf_place_fin_place_lem_4 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w *ᵥ z) i = L (h_eq_hyp_2504 w i) ⬝ᵥ z := by
  simp [WittSubspaceNs1120.infPlaceFinPlaceDef_6, Matrix.mulVec, dotProduct]

theorem witt_subspace_eq_of_inf_place_fin_place_lem_8 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).fin v *ᵥ z) i = L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ z := by
  simp [WittSubspaceNs1120.infPlaceFinPlaceDef_6, Matrix.mulVec, dotProduct]

theorem witt_subspace_mem_of_inf_place_fin_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (h_eq_hyp_4546 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v core_arithmetic_eq_lem_15176 i => ?_⟩
  rw [witt_subspace_eq_of_inf_place_fin_place_lem_8]
  exact witt_subspace_le_of_fin_place_lem_12 v (hT v core_arithmetic_eq_lem_15176 i)
    (witt_subspace_le_of_fin_place_lem_20 v (witt_subspace_prop_lem_742 (h_eq_hyp_4546 _) hxi))

theorem inf_place_log_eq_of_fin_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0) :
    infPlaceFinPlaceExpDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252)
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) *
      w (((WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (h_eq_hyp_2504 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [witt_subspace_eq_of_inf_place_fin_place_lem_4, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold infPlaceFinPlaceExpDef
  simp only [key, ciSup_const]

theorem sum_exists_of_inj_lem_6 {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem inf_place_finrank_le_of_fin_place_lem_6 {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v core_arithmetic_eq_lem_15176 => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr core_arithmetic_eq_lem_15176))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => witt_subspace_le_of_fin_place_lem_20 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have h_ne_zero_hyp_604 : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' h_ne_zero_hyp_604.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have core_arithmetic_eq_lem_23628 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at core_arithmetic_eq_lem_23628
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem witt_subspace_eq_of_inf_place_fin_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R)
    (hF : Frames2 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) {x : Fin n → K} (h_eq_hyp_4546 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have h_inj_hyp_88 : ∀ w, Function.Injective (h_eq_hyp_2504 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := h_eq_hyp_2504 w) (hF.1 w).injective
  have h_inj_hyp_332 : ∀ v ∈ T, Function.Injective (IsArtinGaloisExistsPred252 v) := fun v core_arithmetic_eq_lem_15176 =>
    Function.Injective.of_comp (f := L) (g := IsArtinGaloisExistsPred252 v) (hF.2 v core_arithmetic_eq_lem_15176).injective
  have ha : ∀ v ∈ T, ∀ i, (IsFinPlaceLogFinPlaceNeZeroPred v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v) ≤
      -Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) := fun v core_arithmetic_eq_lem_15176 i =>
    log_le_of_fin_place_lem_2 v (hT v core_arithmetic_eq_lem_15176 i)
      (witt_subspace_le_of_fin_place_lem_20 v (witt_subspace_prop_lem_742 (h_eq_hyp_4546 _) hxi))
  have core_arithmetic_prop_lem_2390 : -infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (IsFinPlaceLogFinPlaceNeZeroPred v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => Finset.sum_le_sum fun i _ => ha v core_arithmetic_eq_lem_15176 i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [infPlaceSubmoduleLogDef, WittSubspaceNs1120.infPlaceFinPlaceDef_6]
    linarith
  have h_step_hyp_1028 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, h_eq_hyp_2504 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sum_exists_of_inj_lem_6 (h_eq_hyp_2504 w) (h_inj_hyp_88 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have diffOnDiffProdDef : ∀ v ∈ T, ∑ i, -Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, IsArtinGaloisExistsPred252 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v core_arithmetic_eq_lem_15176 =>
    sum_exists_of_inj_lem_6 (IsArtinGaloisExistsPred252 v) (h_inj_hyp_332 v core_arithmetic_eq_lem_15176) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => h_step_hyp_1028 w, Finset.sum_congr rfl diffOnDiffProdDef, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at core_arithmetic_prop_lem_2390
  have convex_measure_exists_lem_240 : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, h_eq_hyp_2504 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, IsArtinGaloisExistsPred252 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact inf_place_finrank_le_of_fin_place_lem_6 h0 (witt_subspace_prop_lem_742 (h_eq_hyp_4546 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, h_eq_hyp_2504 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => convex_measure_exists_lem_240 r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem witt_subspace_lt_of_inf_place_lem (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem witt_subspace_lt_of_fin_place_lem_8 (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem witt_subspace_lt_of_inf_place_fin_place_lem_4 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x := by
  have h_ne_zero_hyp_980 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => witt_subspace_lt_of_fin_place_lem_8 v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (witt_subspace_lt_of_inf_place_lem w hx)) _)
    (Finset.prod_pos fun v core_arithmetic_eq_lem_15176 => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)) (h_ne_zero_hyp_980 v))

theorem inf_place_log_mem_of_fin_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => witt_subspace_lt_of_inf_place_lem w hx
  have h_ne_zero_hyp_980 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => witt_subspace_lt_of_fin_place_lem_8 v hx
  have polynomial_rings_eq_lem_4420 : ∀ w i, 0 < (w (L (h_eq_hyp_2504 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have polynomial_rings_eq_lem_4284 : ∀ v ∈ T, ∀ i, 0 < v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) / finiteNorm v x := fun v core_arithmetic_eq_lem_15176 i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)) (h_ne_zero_hyp_980 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => polynomial_rings_eq_lem_4420 w i).ne'
      (Finset.prod_pos fun v core_arithmetic_eq_lem_15176 => Finset.prod_pos fun i _ => polynomial_rings_eq_lem_4284 v core_arithmetic_eq_lem_15176 i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => polynomial_rings_eq_lem_4420 w i).ne'),
    Real.log_prod (fun v core_arithmetic_eq_lem_15176 => (Finset.prod_pos fun i _ => polynomial_rings_eq_lem_4284 v core_arithmetic_eq_lem_15176 i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (polynomial_rings_eq_lem_4420 w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Real.log_prod (fun i _ => (polynomial_rings_eq_lem_4284 v core_arithmetic_eq_lem_15176 i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)).ne' (h_ne_zero_hyp_980 v).ne']

omit [NumberField K] in
theorem inf_place_eq_lem_16 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem inf_place_fin_place_ne_zero_lem (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem witt_subspace_prop_of_inf_place_fin_place_lem_16 {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (h_eq_hyp_2504 : InfinitePlace K → Fin n → Fin R) (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (h_eq_hyp_2504 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x ≠ 0) :
    infPlaceSubmoduleLogDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L' T h_eq_hyp_2504 IsArtinGaloisExistsPred252) (fun v i => IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (h_eq_hyp_2504 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Real.log (finPlaceIdealNormIdealDef_4 T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => witt_subspace_lt_of_inf_place_lem w hx
  have h_ne_zero_hyp_980 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => witt_subspace_lt_of_fin_place_lem_8 v hx
  have h_step_hyp_21442 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => witt_subspace_le_of_fin_place_lem_20 v (hxi j)) zero_le_one
  have h_eq_hyp_2950 : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have h_nat_deg_hyp_70 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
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
      ∑ i, (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (finPlaceIdealNormIdealDef v) := by
    intro v core_arithmetic_eq_lem_15176
    have h1 : ∀ i, -((IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v)) ≤
        (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (finPlaceIdealNormIdealDef v) := by
      intro i
      have hy : 0 < v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v core_arithmetic_eq_lem_15176 i)
      have hy' : 0 < v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := by
        rw [h_eq_hyp_2950]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (h_nat_deg_hyp_70 _) (hT v core_arithmetic_eq_lem_15176 i))
      have hle : v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) ≤ v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) := by
        rw [h_eq_hyp_2950, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (witt_subspace_le_of_fin_place_lem_20 v (inf_place_fin_place_ne_zero_lem _))
      have h2 := log_le_of_fin_place_lem_14 v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (h_ne_zero_hyp_980 v).le (h_step_hyp_21442 v)
      linarith
    calc -∑ i, (IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v)
        = ∑ i, -((IsFinPlaceLogFinPlaceNeZeroPred v (L' (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x) : ℝ) * Real.log (finPlaceIdealNormIdealDef v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (finPlaceIdealNormIdealDef v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (IsArtinGaloisExistsPred252 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (finPlaceIdealNormIdealDef v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have matrix_linear_eq_lem_2540 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => tensorPower w
  have schemesCurvesDef_666 := Finset.sum_le_sum coreArithmeticDef_584
  rw [Finset.sum_add_distrib] at matrix_linear_eq_lem_2540 schemesCurvesDef_666
  rw [Finset.sum_neg_distrib] at schemesCurvesDef_666
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have matrix_linear_eq_lem_9940 : ∑ v ∈ T, (n : ℝ) * Real.log (finPlaceIdealNormIdealDef v) = n * Real.log (finPlaceIdealNormIdealDef_4 T) := by
    have matrix_linear_eq_lem_8308 : finPlaceIdealNormIdealDef_4 T = ∏ v ∈ T, finPlaceIdealNormIdealDef v := rfl
    rw [← Finset.mul_sum, matrix_linear_eq_lem_8308,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (ideal_norm_ideal_ne_zero_of_fin_place_lem_2 v)).ne']
  have matrix_linear_eq_lem_662 := inf_place_log_mem_of_fin_place_lem L T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hx hI hT
  simp only [infPlaceSubmoduleLogDef, WittSubspaceNs1120.infPlaceFinPlaceDef_6]
  rw [e1] at matrix_linear_eq_lem_2540
  rw [matrix_linear_eq_lem_9940] at schemesCurvesDef_666
  linarith

end ExplicitBounds.WittSubspaceNs696
