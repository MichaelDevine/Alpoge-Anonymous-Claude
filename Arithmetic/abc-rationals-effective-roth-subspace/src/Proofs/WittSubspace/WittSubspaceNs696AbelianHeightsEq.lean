import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem WittSubspaceNs322.abelian_heights_eq_lem_22 {A : WittSubspaceNs1120 K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (h : WittSubspaceNs322 A a b x lam) : Monotone lam := by
  intro i j hij
  obtain ⟨hli, hx⟩ := h
  rw [(hx j).2.1]
  refine (hx i).2.2 (x j) (hx j).1 fun hmem => ?_
  have hj : j ∉ {l : Fin n | l.val < i.val} := fun hl =>
    absurd hl (not_lt.mpr (Fin.le_iff_val_le_val.mp hij))
  exact hli.notMem_span_image hj hmem

theorem exp_le_of_inf_place_lem_8 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) : Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ infPlaceFinPlaceExpDef A b z := by
  unfold infPlaceFinPlaceExpDef
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove w)
  exact le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i))
    (Set.finite_range _).bddAbove i

omit [NumberField K] in
theorem det_prop_of_matrix_lem_24 {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (h : ∀ i j, IsIntegral ℤ
    (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin m) (Fin m) (𝓞 K) := fun i j => ⟨M i j, h i j⟩
  have hM : M = (algebraMap (𝓞 K) K).mapMatrix M' := by
    ext i j
    rfl
  rw [hM, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

theorem det_le_of_matrix_lem_20 {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (E : ℝ) (hE : ∀ i j,
    house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  have h := Matrix.det_le (abv := NumberField.place φ) (x := E) (A := M) fun i j => by
    rw [NumberField.place_apply]
    exact (norm_embedding_le_house _ φ).trans (hE i j)
  rw [NumberField.place_apply] at h
  simpa [Fintype.card_fin, nsmul_eq_mul] using h

theorem finrank_le_of_inf_place_lem {δ : K} (hδ : IsIntegral ℤ δ) (prop_fld_1244 : δ ≠ 0) {H : ℝ} (h_le_hyp_1782 : 1 ≤ H)
    (hH : house δ ≤ H) (w : InfinitePlace K) : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ := by
  classical
  let α : 𝓞 K := ⟨δ, hδ⟩
  have hα : α ≠ 0 := fun h => prop_fld_1244 (congrArg (fun y : 𝓞 K => (y : K)) h)
  have hN : (1 : ℝ) ≤ ∏ w' : InfinitePlace K, w' δ ^ w'.mult := by
    have h1 : (1 : ℝ) ≤ |Algebra.norm ℚ ((α : 𝓞 K) : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_one, ← Int.cast_abs, Rat.cast_intCast, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hα)
    rw [InfinitePlace.prod_eq_abs_norm]
    exact_mod_cast h1
  have hle : ∀ w' : InfinitePlace K, w' δ ≤ H := fun w' => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact (norm_embedding_le_house δ _).trans hH
  have h_prod_mem_hyp_4 : ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w' ∈ Finset.univ.erase w, w' δ ^ w'.mult
        ≤ ∏ w' ∈ Finset.univ.erase w, H ^ w'.mult :=
          Finset.prod_le_prod₀ (fun w' _ => pow_nonneg (apply_nonneg _ _) _)
            fun w' _ => pow_le_pow_left₀ (apply_nonneg _ _) (hle w') _
      _ = H ^ ∑ w' ∈ Finset.univ.erase w, w'.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ Module.finrank ℚ K := by
          refine pow_le_pow_right₀ h_le_hyp_1782 ?_
          rw [← InfinitePlace.sum_mult_eq]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at hN
  have h_step_hyp_52890 : 0 < H ^ Module.finrank ℚ K := pow_pos (by linarith) _
  have deriv_coeff_nat_deg_le_lem_6 : (H ^ Module.finrank ℚ K)⁻¹ ≤ w δ ^ w.mult := by
    rw [inv_le_iff_one_le_mul₀ h_step_hyp_52890]
    calc (1 : ℝ) ≤ _ := hN
      _ ≤ w δ ^ w.mult * H ^ Module.finrank ℚ K :=
          mul_le_mul_of_nonneg_left h_prod_mem_hyp_4 (pow_nonneg (apply_nonneg _ _) _)
  rcases le_or_gt 1 (w δ) with h1 | h1
  · exact le_trans (inv_le_one_of_one_le₀ (one_le_pow₀ h_le_hyp_1782)) h1
  · exact deriv_coeff_nat_deg_le_lem_6.trans (pow_le_of_le_one (apply_nonneg _ _) h1.le (InfinitePlace.mult_ne_zero))

omit [NumberField K] in
theorem det_ne_zero_of_matrix_lem_8 (hCB : MatrixStruct78) (s : ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : M.det ≠ 0) : (matrixMatrixDef_300 s M).det ≠ 0 := by
  have h := (hCB K n s M M⁻¹).1
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), (hCB K n s M M⁻¹).2.1] at h
  exact det_ne_zero_of_right_inverse h.symm

omit [NumberField K] in
theorem det_ne_zero_of_lin_indep_matrix_lem_4 {M : Matrix (Fin n) (Fin n) K} (h : LinearIndependent K fun i => M i) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

theorem exp_prop_of_inf_place_fin_place_lem (h_step_hyp_44440 : MatrixDetProdStruct10) {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ}
    (hL : IsExpLePred6 L h₁) (hh₁ : 0 ≤ h₁) (T : Finset (FinitePlace K)) (h_eq_hyp_2504 : InfinitePlace K → Fin n
        → Fin R)
    (IsArtinGaloisExistsPred252 : FinitePlace K → Fin n → Fin R) (h_step_hyp_39358 : ∀ w, LinearIndependent K fun i => L (h_eq_hyp_2504 w i))
    (b : InfinitePlace K → Fin n → ℝ) (β : ℝ) (hb : ∀ w i, b w i ≤ β) (z : Fin n → K)
    (hz : ∀ j, IsIntegral ℤ (z j)) (h_step_hyp_21172 : z ≠ 0) :
    Real.exp (-β) * (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (Module.finrank ℚ K + 1))⁻¹ ≤
      infPlaceFinPlaceExpDef (WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252) b z := by
  classical
  set A := WittSubspaceNs1120.infPlaceFinPlaceDef_6 L T h_eq_hyp_2504 IsArtinGaloisExistsPred252
  set m := infPlaceFinPlaceExpDef A b z
  set H : ℝ := (n.factorial : ℝ) * Real.exp (n * h₁)
  have h_step_hyp_26740 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  have h_le_hyp_1782 : 1 ≤ H := by
    have : 1 ≤ Real.exp (n * h₁) := Real.one_le_exp (by positivity)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact one_le_mul_of_one_le_of_one_le hf this
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_step_hyp_21172 (funext hc)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (K := K) (α := ⟨z j, hz j⟩)
    (fun h => hj (congrArg (fun y : 𝓞 K => (y : K)) h))
  set w := InfinitePlace.mk σ
  have hwz : 1 ≤ w (z j) := by
    rw [InfinitePlace.apply]
    exact hσ
  set M := A.inf w
  have h_eq_hyp_3526 : LinearIndependent K fun i => M i := h_step_hyp_39358 w
  have diff_det_eq_of_matrix_lem_6 : M.det ≠ 0 := det_ne_zero_of_lin_indep_matrix_lem_4 h_eq_hyp_3526
  have h_det_hyp_74 : ∀ r c, IsIntegral ℤ (M r c) := fun r c => (hL _ _).1
  have h_val_hyp_170 : ∀ y : K, w y ≤ house y := fun y => by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_embedding_le_house y _
  have h_step_hyp_27862 : ∀ r c, house (M r c) ≤ Real.exp h₁ := fun r c => (hL _ _).2
  have h_det_le_hyp_2 : house M.det ≤ H := by
    calc house M.det ≤ _ := det_le_of_matrix_lem_20 M _ h_step_hyp_27862
      _ = H := by simp only [H, Real.exp_nat_mul]
  have h_step_hyp_16040 := finrank_le_of_inf_place_lem (det_prop_of_matrix_lem_24 M h_det_hyp_74) diff_det_eq_of_matrix_lem_6 h_le_hyp_1782 h_det_le_hyp_2 w
  have hm0 : 0 ≤ m :=
    le_trans (mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (exp_le_of_inf_place_lem_8 A b z w j)
  have artin_galois_le_lem_3434 : ∀ r, w ((M *ᵥ z) r) ≤ Real.exp β * m := fun r => by
    have h1 := exp_le_of_inf_place_lem_8 A b z w r
    have h2 : w ((M *ᵥ z) r) ≤ Real.exp (b w r) * m := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
      exact h1
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hb w r)) hm0)
  have h_step_hyp_41694 : M.det * z j = (M.updateCol j (M *ᵥ z)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul]
  set C := max (Real.exp h₁) (Real.exp β * m)
  set complexAnalyticDef_134 : Fin n → ℝ := fun c => if c = j then Real.exp β * m else Real.exp h₁
  have h_le_hyp_350 : ∀ c, 0 ≤ complexAnalyticDef_134 c := fun c => by
    simp only [complexAnalyticDef_134]
    split_ifs <;> positivity
  have h_le_hyp_3902 : ∀ c, complexAnalyticDef_134 c ≤ C := fun c => by
    simp only [complexAnalyticDef_134]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hD := h_step_hyp_44440 K w.1 n (M.updateCol j (M *ᵥ z)) (fun _ => 1) (fun _ => C) complexAnalyticDef_134 1 zero_le_one
    (fun _ => zero_le_one) (fun _ => le_trans (h_le_hyp_350 j) (h_le_hyp_3902 j)) h_le_hyp_350 (fun r c => by
      rw [one_mul, one_mul, min_eq_right (h_le_hyp_3902 c), updateCol_apply]
      simp only [complexAnalyticDef_134]
      split_ifs with hc
      · exact artin_galois_le_lem_3434 r
      · exact (h_val_hyp_170 _).trans (h_step_hyp_27862 r c))
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ c, complexAnalyticDef_134 c ≤ Real.exp β * m * Real.exp h₁ ^ n := by
    rw [Fintype.prod_eq_mul_prod_compl j complexAnalyticDef_134]
    have : ∏ c ∈ ({j}ᶜ : Finset (Fin n)), complexAnalyticDef_134 c ≤ Real.exp h₁ ^ n := by
      calc ∏ c ∈ ({j}ᶜ : Finset (Fin n)), complexAnalyticDef_134 c
          = ∏ c ∈ ({j}ᶜ : Finset (Fin n)), Real.exp h₁ := Finset.prod_congr rfl fun c hc => by
            simp only [complexAnalyticDef_134, if_neg (Finset.mem_compl.mp hc ∘ Finset.mem_singleton.mpr)]
        _ = Real.exp h₁ ^ ({j}ᶜ : Finset (Fin n)).card := Finset.prod_const _
        _ ≤ Real.exp h₁ ^ n := by
          refine pow_le_pow_right₀ h_step_hyp_26740 ?_
          simpa using Finset.card_le_univ ({j}ᶜ : Finset (Fin n))
    simp only [complexAnalyticDef_134, if_pos rfl]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have key : (H ^ Module.finrank ℚ K)⁻¹ ≤ H * Real.exp β * m := by
    calc (H ^ Module.finrank ℚ K)⁻¹ ≤ w M.det := h_step_hyp_16040
      _ ≤ w M.det * w (z j) := le_mul_of_one_le_right (apply_nonneg _ _) hwz
      _ = w.1 (M.updateCol j (M *ᵥ z)).det := by rw [← h_step_hyp_41694, map_mul]; rfl
      _ ≤ (n.factorial : ℝ) * 1 ^ n * (∏ _i : Fin n, (1 : ℝ)) *
            min (∏ _i : Fin n, C) (∏ c, complexAnalyticDef_134 c) := hD
      _ ≤ (n.factorial : ℝ) * (Real.exp β * m * Real.exp h₁ ^ n) := by
          simp only [one_pow, mul_one, Finset.prod_const_one]
          exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans mvpoly_poly_tot_deg_le_lem_206) (by positivity)
      _ = H * Real.exp β * m := by
          simp only [H, Real.exp_nat_mul]
          ring
  have h_norm_lt_hyp_74 : 0 < H := by linarith
  calc Real.exp (-β) * (H ^ (Module.finrank ℚ K + 1))⁻¹
      = (H ^ Module.finrank ℚ K)⁻¹ * (Real.exp (-β) * H⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
    _ ≤ (H * Real.exp β * m) * (Real.exp (-β) * H⁻¹) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = m := by
        rw [Real.exp_neg]
        field_simp

end ExplicitBounds.WittSubspaceNs696
