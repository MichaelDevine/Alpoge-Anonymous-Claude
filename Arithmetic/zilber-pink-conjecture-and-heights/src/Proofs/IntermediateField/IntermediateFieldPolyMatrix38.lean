import Proofs.IntermediateField.IntermediateFieldPolyMatrix24

set_option autoImplicit false
open aux_sym_4729.AuxNs619 (aux_sym_9563 aux_sym_3759 aux_sym_3147 aux_sym_7410 aux_le_lem_1436 aux_sym_4611 aux_sym_5202)
variable {R₀ : ℕ} (B₀ : aux_sym_4729.aux_sym_6058 R₀)

section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.R
open Matrix aux_sym_9078
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
theorem aux_lem_19291 {κ : Type} [Fintype κ] [DecidableEq κ] {c C : ℝ} (H : aux_sym_4729.AuxNs619.auxDef_13896 κ c C) : aux_sym_4729.AuxNs619.auxDef_12101 κ c C := by
  intro Q A P P' χ ν e w d s h0 t
  have e1 : matrixDef_73 P * matrixDef_73 P' = 1 := by rw [← eq_of_matrix_lem_87, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, matrixDef_73 P * (matrixDef_73 P' * X) = X := fun X => by rw [← mul_assoc, e1, one_mul]
  have aux_sym_7858 : ∀ X, (matrixDef_73 P')ᵀ * ((matrixDef_73 P)ᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e1, transpose_one, one_mul]
  have u : IsUnit ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P).det := by
    have := isUnit_det_of_right_inverse e1
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixDef_73 (P' * A * P))ᵀ * ((matrixDef_73 P)ᵀ * Q * matrixDef_73 P) = (matrixDef_73 P)ᵀ * Q * matrixDef_73 P * matrixDef_73 (P' * A * P) := by
    simp only [eq_of_matrix_lem_87, transpose_mul, mul_assoc, e2, aux_sym_7858]
    rw [← mul_assoc _ Q, s, mul_assoc]
  refine H _ χ ν {P' * A * P} w h0 (fun _ h => ?_) _ rfl (Submodule.subset_span ⟨_, rfl, ?_⟩)
  · rw [h, s', trace_mul_comm, mul_assoc _ _ (matrixDef_73 (P' * A * P)), nonsing_inv_mul_cancel_left _ _ u]
    simp only [eq_of_matrix_lem_87, mul_assoc, e2]
    rwa [trace_mul_comm, mul_assoc, mul_assoc, e1, mul_one]
  · rw [mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]
end aux_sym_6671.R
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 IntermediateField
variable {g : ℕ}
open aux_sym_2859 in
theorem aux_exists_lem_266 (aux_sym_1247 : AuxNs459) (aux_sym_6438 : ringHomComplexDef_24) (d : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) {g M : ℕ} {c₁ : ℝ} {𝒯 : _} (hM : 0 < M) (aux_sym_3185 : 4 ∣ M) (B : Base g M c₁ 𝒯)
    (a1 : ringHomComplexDef_52 g M) : ∀ (τ : aux_sym_3628 g) k σ, AuxStruct101 M k τ → aux_sym_34 k σ → ∃ u, AuxNs1714 σ τ τ u ∧ aux_sym_9078.AuxNs1940 M (u M) 1 := by
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast aux_lem_30912 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (aux_lem_14276 hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), eq_of_complex_lem_463] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : aux_sym_9078.AuxNs1940 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_step_15108, h⟩ := mk.val
  replace h : ∀ c, σ (aux_sym_9136 M τ c) = κ * aux_sym_9136 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [aux_eq_lem_9178] at p
    rw [aux_eq_lem_16537 d hk.1, aux_eq_lem_16537 d mk.tgt, ← aux_eq_lem_11814 d hk.1, h M _ (by positivity) dvd_rfl, aux_eq_lem_11814 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := aux_sym_2859.aux_sym_4059.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, aux_sym_27, aux_sym_27, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 aux_sym_8380 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * aux_sym_9136 M τ c₀ / σ (aux_sym_9136 M τ c₀), div_ne_zero (mul_ne_zero h_step_15108 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [aux_sym_177, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_step_30728 := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (aux_sym_3185.mul_left 2)) (aux_sym_7137 (aux_sym_3185.mul_left 2))
  have aux_sym_5663 : M ∣ 2 * M ^ 2 := (dvd_pow_self M two_ne_zero).mul_left 2
  have u4 := (aux_iff_lem_503.1 (mk.aux_sym_6375 M _ (by positivity) aux_sym_5663)).trans (aux_iff_lem_503.1 (aux_sym_7137 aux_sym_5663 u1))
  have m1 := (aux_sym_6438 g).1 σ _ _ _ _ _ _ mk ((aux_sym_6438 g).2 γ τ' mk.tgt h_step_30728)
  obtain e | e := (B.aux_sym_6874 γ hγ).imp (aux_sym_7137 (Dvd.intro_left 2 rfl)) (aux_sym_7137 (Dvd.intro_left 2 rfl))
  · exact ⟨_, m1, by simpa only [aux_iff_lem_503, map_mul, u4, map_one, mul_one] using e⟩
  · have aux_sym_1112 := (aux_sym_6438 g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr (aux_iff_lem_503.2 rfl))
    rw [(aux_sym_1247 g).1 (Subtype.val (⟨-1, _⟩ : aux_sym_5458 g)), show aux_sym_345 (-1 : AuxNs196 g ℤ) = -1 from (eq_of_matrix_lem_561 _).trans (congrArg _ matrix_eq_lem_14),
      ((aux_sym_1247 g).2.2.1 _).2] at aux_sym_1112
    exact ⟨_, (aux_sym_6438 g).1 σ _ _ _ _ _ _ m1 aux_sym_1112, by
      simp only [aux_iff_lem_503, map_mul, u4, aux_iff_lem_503.1 e, map_one, map_neg, mul_one, neg_mul_neg]⟩
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs2526
open Matrix
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 ex aux_sym_345)
theorem aux_lem_23992 {g M : ℕ} (hM : 0 < M) (d3 : 3 ∣ M) (H : aux_sym_9078.ringHomComplexDef_52 g M) : aux_sym_4729.AuxNs619.auxDef_6282 g (ex (1 / (2 * M ^ 2))) := by
  have n0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨IsIntegral.of_pow (n := 2 * M ^ 2) (by positivity) ?_, fun σ s τ t => ?_⟩
  · have : ((2 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (1 / (2 * M ^ 2))) = 2 * Real.pi * Complex.I := by
      push_cast; field_simp
    rw [ex, ← Complex.exp_nat_mul, this, Complex.exp_two_pi_mul_I]; exact isIntegral_one
  obtain ⟨τ', v, m, k, e1, e2⟩ := H σ τ t
  rw [s, ex, ex, Complex.exp_eq_exp_iff_exists_int] at e2
  obtain ⟨j, e2⟩ := e2
  have aux_sym_7858 : (1 : ℂ) = k + j * (2 * M ^ 2) := by
    have := mul_left_cancel₀ Complex.two_pi_I_ne_zero
      (e2.trans (show _ = 2 * Real.pi * Complex.I * (k / (2 * M ^ 2) + j) by ring))
    field_simp at this; linear_combination this
  have aux_sym_755 : (1 : ℤ) = k + j * (2 * M ^ 2) := by exact_mod_cast aux_sym_7858
  refine ⟨τ', v, m, fun a b => ?_⟩
  have c := m.aux_sym_6375 3 (2 * M ^ 2) (by positivity) (Dvd.dvd.mul_left (dvd_pow d3 two_ne_zero) 2) a b
  obtain ⟨r, rfl⟩ := d3
  have d : (3 : ℤ) ∣ k - 1 := ⟨-(j * 6 * r ^ 2), by push_cast at aux_sym_755; linear_combination -aux_sym_755⟩
  have : ((3 : ℕ) : ℤ) ∣ (fromBlocks (k • 1) 0 0 1 - 1 : AuxNs196 g ℤ) a b := by
    rcases a with a | a <;> rcases b with b | b
    · by_cases h : a = b
      · subst h; simpa only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Nat.cast_ofNat] using d
      · simp only [Matrix.sub_apply, fromBlocks_apply₁₁, Matrix.smul_apply, one_apply_ne h, one_apply_ne (Sum.inl_injective.ne h), smul_zero, sub_zero, dvd_zero]
    all_goals simp [one_apply]
  rw [e1] at c
  simpa only [Matrix.sub_apply, sub_add_sub_cancel] using dvd_add c this
end aux_sym_6671.aux_sym_4958.AuxNs2526
end
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_9078 aux_sym_9078.AuxNs6879
open scoped Kronecker
variable {g : ℕ}
theorem aux_lem_21690 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_7098 : aux_sym_9301) {g : ℕ} (z₀ : aux_sym_4729.AuxNs619.aux_sym_4990 g R₀) : aux_sym_9563 20 R₀ (aux_sym_4729.AuxNs619.auxDef_9286 g) := by
  obtain ⟨c₀, c₁, c₂, C, ⟨c0, red⟩, ⟨c1, aux_sym_9858⟩, ⟨c2, s1⟩, aux_sym_6198, hA⟩ := z₀.red
  have aux_sym_10146 := lt_min c1 c2
  replace aux_sym_6198 := aux_sym_6671.R.aux_lem_19291 aux_sym_6198
  have io := z₀.io
  obtain ⟨A, hA, aux_sym_6895⟩ : ∃ A : ℕ, C ≤ A ∧ A ≤ R₀ := ⟨_, hA, le_rfl⟩
  obtain ⟨c, hc, aux_sym_3044⟩ : ∃ c, (∀ x : ℕ, ((2 * (A * (x * (x * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + 1)) + 1) ^ Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) ^
      Fintype.card (aux_sym_6975 g × aux_sym_6975 g) ≤ (x + 2) ^ c) ∧ c ≤ aux_sym_4729.A 20 R₀ :=
    ⟨_, fun x => aux_le_lem_1436 (aux_le_lem_1436 (aux_sym_3147 (aux_sym_7410 (aux_sym_5202 2) (aux_sym_7410 (aux_sym_5202 A) (aux_sym_3147 (aux_sym_7410 aux_sym_4611 (aux_sym_7410 aux_sym_4611 (aux_sym_5202 _))) (aux_sym_5202 1)))) (aux_sym_5202 1)) _) _, by
      rw [Fintype.card_prod]; exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))⟩
  refine ⟨c, aux_sym_3044, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : aux_sym_8690 _ fun τ => AuxNs143 c₀ τ ∧ AuxNs2893 δ (aux_sym_9078.aux_sym_47 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.aux_sym_47 aux_sym_1247 h₁ h₂ _ _⟩⟩
  generalize aux_sym_9078.aux_sym_47 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + 1) = X
  have : ∀ τ, AuxNs143 c₀ τ ∧ AuxNs2893 δ τ₁ τ → ∃ M : Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixDef_73 M *ᵥ w = aux_sym_4028 T → T * aux_sym_822 τ₁ = aux_sym_822 τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixDef_73 M *ᵥ w = aux_sym_4028 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 aux_sym_7858 using fun q : aux_sym_6975 g × aux_sym_6975 g => e (aux_sym_7081 (single q.1 q.2 1)) (of_matrix_lem_47 _)
    choose Z aux_sym_5944 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) ℝ, P = Matrix.of fun p q => aux_sym_4028 (aux_sym_4055 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixDef_73 (Matrix.of fun p q : aux_sym_6975 g × aux_sym_6975 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixDef_73, aux_sym_7081, hP, aux_sym_4028] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (aux_sym_5944 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ aux_sym_10146 ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ c1 (aux_sym_9858 τ r).1).1 _ aux_sym_10146 (min_le_left _ _))).2 _ _
      ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ c2 (s1 _ _ (aux_sym_9858 τ₁ r₁).1).2).1 _ aux_sym_10146 (min_le_right _ _))).1
    have aux_sym_1208 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, aux_sym_4028 (aux_sym_4055 ℝ ψ) ᵥ* (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹ * P) = aux_sym_4028 (aux_sym_4055 ℝ ψ) ᵥ* (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := trace_eq_of_matrix_lem_26 p1 (aux_eq_lem_6915 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (aux_sym_4055 ℝ (φ q))).trans ?_
      rw [← aux_eq_lem_12815, ← map_mul, trace_eq_of_matrix_lem, aux_sym_7858 q ψ m, ← trace_eq_of_matrix_lem, map_mul, aux_eq_lem_12815, ← this,
        show aux_sym_4028 (aux_sym_4055 ℝ (aux_sym_7081 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [aux_sym_4028, aux_sym_7081]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [aux_sym_4028, aux_sym_7081, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹ = G at w aux_sym_1208 k
    have s : Gᵀ = G := aux_sym_1208.1
    have aux_sym_5336 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have aux_sym_5555 : Pᵀ * G = G * P := by
      have := congrArg transpose aux_sym_5336
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, aux_sym_5336, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := aux_sym_6671.R.trace_card_le_of_matrix_lem (aux_sym_1208.isUnit.mul_left_cancel (by rw [← mul_assoc, ← aux_sym_5555, mul_assoc, aux_sym_5336]) : P * P = P)
    have aux_sym_3657 : P * P = P := aux_sym_1208.isUnit.mul_left_cancel (by rw [← mul_assoc, ← aux_sym_5555, mul_assoc, aux_sym_5336])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • aux_sym_4028 (aux_sym_4055 ℝ φ₀), u.map (aux_sym_4055 ℝ), ?_⟩
    · have := aux_sym_6198 G _ 1 1 _ (δ * (δ * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + 1) (one_mul 1) (by simpa [matrixDef_73] using w) aux_sym_1208.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, aux_sym_5555, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, aux_sym_3657, trace_smul, trace_smul, aux_sym_4350, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • aux_sym_4055 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, aux_sym_4028, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← aux_sym_5555, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit aux_sym_1208.isUnit this
  choose! f f1 f2 aux_sym_2616 using this
  refine aux_lem_21111 (card_lem_97 fun _ => card_lem_97 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := aux_sym_2616 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 IntermediateField
variable {g : ℕ}
open aux_sym_9078.aux_sym_7320.T in
theorem of_card_lem_49 (h2 : AuxNs459) (d1 : auxDef_7556) (f1 : aux_sym_2859.aux_sym_5369) {M : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (m₀ : M ≤ R₀)
    (io : Fintype.card (aux_sym_6975 g) ≤ R₀) : aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_12467 g M) := by
  classical
  have aux_sym_6446 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (aux_sym_6119 g M → aux_sym_6119 g M)) ×ˢ
    Fintype.piFinset fun _ : aux_sym_6119 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const, Fintype.card_fun,
      Fintype.card_fin, (aux_lem_5273 hM).card_nthRootsFinset]
    exact (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, aux_sym_6438⟩ := f1 k (aux_sym_6119 g M × aux_sym_6119 g M) (fun p => aux_sym_177 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * aux_sym_9136 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * aux_sym_9136 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_step_15108, v⟩ := m.val
      obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := aux_sym_619 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff aux_sym_6446.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 aux_sym_9368 using fun c : aux_sym_6119 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (aux_sym_9136 M τ c) = κ / s * (ξ c / ζ (f c) * aux_sym_9136 M (aux_sym_9078.aux_sym_47 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using aux_sym_7014 (f c)
        rw [aux_sym_9368] at this
        rw [s2, show σ (aux_sym_9136 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), aux_sym_9078.aux_sym_47 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset aux_sym_6446 _).2 (by rw [div_pow, x1, aux_sym_7014, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [aux_sym_177, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_step_15108 s0)]
  exact ⟨k₁, a2, ⟨m.src, a1, a2 hζ, fun c₀ c => aux_sym_6438 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.aux_sym_7320 IntermediateField
variable {g : ℕ}
theorem aux_lem_12410 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3338 : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) {g : ℕ} (z₀ : aux_sym_4729.AuxNs619.aux_sym_4990 g R₀) : aux_sym_9563 10 R₀ (aux_sym_4729.AuxNs619.auxDef_5104 g) := by
  obtain ⟨M, m₀, hM, d, ⟨_, 𝒯, b⟩, a1, -⟩ := z₀.aux_sym_5807
  have d3 : 3 ∣ M := dvd_trans ⟨4, rfl⟩ d
  have aux_sym_8244 := aux_exists_lem_266 aux_sym_1247 (AuxNs6879.aux_sym_1992 l1 aux_sym_1247) aux_sym_3338 c2 hM (dvd_trans ⟨3, rfl⟩ d) b a1
  obtain ⟨C, aux_sym_3044, aux_sym_8421⟩ := of_card_lem_49 B₀ aux_sym_1247 aux_sym_3338 f1 b hM m₀ z₀.io
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, aux_sym_4729.AuxNs4961.aux_sym_255 B₀ ((aux_sym_4729.AuxNs619.aux_sym_53 (aux_lem_5273 hM) (by positivity)).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))) aux_sym_3044,
    fun k τ S f h => ?_⟩
  obtain ⟨k₁, a, b, c⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) S inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => h σ fun a m => s a (le_sup_right (b := k) m)
  refine ⟨k₁, le_sup_right.trans a, b.2.1, c.trans ?_, fun σ s => ?_⟩
  · exact (Nat.mul_le_mul_right _ (finrank_sup_le _ k)).trans (le_of_eq (by ring))
  · obtain ⟨v, x, y⟩ := aux_sym_8244 τ k₁ σ b s
    exact ⟨v, x, aux_iff_lem_503.2 ((aux_iff_lem_503.1 (x.aux_sym_6375 3 M hM d3)).trans (aux_iff_lem_503.1 (aux_sym_7137 d3 y)))⟩
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 IntermediateField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 aux_sym_3388 aux_lem_9112 aux_lem_5273)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_19802 {g M : ℕ} (hM : 0 < M) (m₀ : M ≤ R₀) (aux_sym_8421 : aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_12467 g M)) : aux_sym_9563 10 R₀ fun C => ∀ (k : AuxStruct297) (τ : aux_sym_3628 g),
    FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ringHomComplexDef_22 σ τ) →
      ∃ k₁, AuxStruct101 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨C, aux_sym_3044, aux_sym_8421⟩ := aux_sym_8421
  have aux_sym_2279 : IsIntegral ℚ _ := ((aux_lem_5273 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, aux_sym_4729.AuxNs4961.aux_sym_255 B₀ ((aux_sym_4729.AuxNs619.aux_sym_53 (aux_lem_5273 hM) (by positivity)).trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))) aux_sym_3044,
    fun k τ f h => ?_⟩
  obtain ⟨k₁, -, a, b⟩ := aux_sym_8421 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 IntermediateField
open aux_sym_9078.aux_sym_7320 (AuxStruct297 AuxStruct101 aux_sym_3388 aux_lem_9112 aux_lem_5273)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem aux_lem_9661 (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_3338 : aux_sym_7320.auxDef_7556) (f1 : aux_sym_2859.aux_sym_5369) {g : ℕ} (z₀ : aux_sym_4729.AuxNs619.aux_sym_4990 g R₀) :
    aux_sym_9563 25 R₀ (aux_sym_4729.AuxNs619.auxDef_474 g) := by
  obtain ⟨M, m₀, hM, -, ⟨_, 𝒯, aux_sym_1749⟩, -, a, a₀, b, b₀, aux_sym_3044⟩ := z₀.aux_sym_5807
  obtain ⟨C, c₀, dg⟩ := aux_lem_19802 B₀ hM m₀ (of_card_lem_49 B₀ aux_sym_1247 aux_sym_3338 f1 aux_sym_1749 hM m₀ z₀.io)
  obtain ⟨e, e₀, aux_sym_407⟩ := z₀.aux_sym_407
  obtain ⟨c, hc, c₁⟩ : ∃ c, (∀ x : ℕ, ((a * (C * x) ^ b + 2) ^ e + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ aux_sym_4729.A 25 R₀ :=
    ⟨_, fun x => aux_le_lem_1436 (aux_sym_3147 (aux_le_lem_1436 (aux_sym_3147 (aux_sym_7410 (aux_sym_5202 a) (aux_le_lem_1436 (aux_sym_7410 (aux_sym_5202 C) aux_sym_4611) b)) (aux_sym_5202 2)) e) (aux_sym_5202 2)) e, (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))⟩
  refine ⟨c, c₁, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := aux_sym_3044 _ τ i.1 (finrank_lem_3 i)
  obtain ⟨m1, aux_sym_1112⟩ := (aux_sym_3490 g).2.2.2.2 τ i.1
  have n1 := ((aux_sym_9088 g τ).2.1 _ h1).1
  have aux_sym_6544 := ((aux_sym_9088 g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → aux_sym_179 x τ ⊆ aux_sym_179 y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : aux_sym_179 (aux_sym_9078.aux_decl_364 τ) τ = aux_sym_179 𝔥 τ := ((((aux_sym_5791 g _ τ aux_sym_6544).2.2.2.1 _ n1).2 (mono (aux_sym_1112 _ h1.2.2))).2 h2.le)
  obtain ⟨h_step_20775, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := (aux_sym_5655 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (aux_sym_5655 g h_step_20775 τ).2 aux_sym_6212
  obtain ⟨-, aux_sym_1323, aux_sym_1492⟩ := (aux_sym_5655 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := aux_sym_407 𝔥 h_step_20775 τ N n1 aux_sym_6212.1 aux_sym_9003 aux_sym_4882 p1 h3
  obtain ⟨N₂, aux_sym_1252, aux_sym_8663⟩ := aux_sym_407 h_step_20775 𝔩 τ N₁ aux_sym_6212.1 t.1 (aux_sym_1492 _ τ aux_sym_6212.1 (by rw [aux_sym_2337, ← w]; exact mono m))
    ((p2 _ τ aux_sym_6544 (by rw [aux_sym_2337, w])).trans (aux_sym_1112 _ (((aux_sym_3490 g).2.2.1 𝔩 _).2 t.1.2.2))) aux_sym_1323 r2
  refine ⟨N₂, aux_sym_1252.trans (le_trans ?_ (hc _)), aux_sym_8663⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879
open aux_sym_9078.aux_sym_7320 (AuxStruct297 aux_sym_3388 auxDef_7556 aux_sym_5360 aux_lem_9112)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : AuxStruct297) (τ : aux_sym_3628 g) {N N' : ℕ}
variable {k τ}
theorem aux_lem_15203 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (a1 : auxDef_7294) (aux_sym_3338 : auxDef_7556)
    (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) {g : ℕ} (z₀ : aux_sym_4729.AuxNs619.aux_sym_4990 g R₀) (z₁ : aux_sym_4729.AuxNs619.aux_sym_4990 (aux_sym_11009 g) R₀) : aux_sym_9563 30 R₀ (aux_sym_4729.AuxNs619.auxDef_6579 g) := by
  obtain ⟨c, c₀, d1⟩ := aux_lem_9661 B₀ aux_sym_1247 aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_3338 f1 z₀
  obtain ⟨e, e₀, d2⟩ := aux_lem_9661 B₀ aux_sym_1247 aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_3338 f1 z₁
  obtain ⟨C, C₀, d3⟩ := aux_lem_12410 B₀ l1 aux_sym_1247 aux_sym_3338 c2 f1 z₀
  obtain ⟨c', hc, c₁⟩ : ∃ c, (∀ x : ℕ, (C * x + 2) ^ e ≤ (x + 2) ^ c) ∧ c ≤ aux_sym_4729.A 29 R₀ :=
    ⟨_, fun x => aux_le_lem_1436 (aux_sym_3147 (aux_sym_7410 (aux_sym_5202 C) aux_sym_4611) (aux_sym_5202 2)) e, (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))⟩
  refine ⟨c' + c, (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ringHomComplexDef_22 σ τ := fun σ s => by
    obtain ⟨v, aux_sym_6589⟩ := o σ s
    exact ⟨τ, v, 1, aux_sym_6589, by rw [(aux_sym_1247 g).1, show aux_sym_345 (1 : aux_sym_5458 g).1 = 1 from matrix_eq_lem_14, ((aux_sym_1247 g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, aux_sym_6544⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, ringHomComplexDef_22] using sf σ s
  rw [Finset.card_singleton, mul_one] at aux_sym_3657
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, aux_sym_345 A ∈ 𝔩 → b • A ∈ aux_sym_4312 k τ N := by
    by_contra! hn
    choose! F aux_sym_849 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => aux_sym_849 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_302 l1 aux_sym_1247 aux_sym_3490 aux_sym_10256 aux_sym_6849 a1 aux_sym_5336 (fun τ 𝔩 => d2 k' τ 𝔩 aux_sym_5555) o' t m p
    replace aux_sym_8407 := aux_sym_8407.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_3657 2) e).trans (hc _))
    exact hF b aux_sym_3389 aux_sym_8407 (aux_le_lem_2086 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨aux_sym_3389, aux_sym_8407⟩)) (aux_sym_6691 _ (hA b aux_sym_3389 aux_sym_8407)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul aux_sym_8407 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    aux_mem_lem_1395 l1 aux_sym_1247 t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := aux_sym_6544 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show aux_sym_345 (b • A) = _ from eq_of_matrix_lem_325 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (aux_sym_6691 N h0 A a) _
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs2526
open Matrix aux_sym_3199 Filter Topology IntermediateField
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_345)
theorem aux_lem_12520 (a3 : aux_sym_9078.auxDef_798) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_5923 : auxDef_2904) (aux_sym_5630 : aux_sym_2902.auxDef_10222) (aux_sym_8374 : auxDef_8587) (S : aux_sym_10109) (D : AuxStruct54) {g : ℕ} (z₀ : aux_sym_4729.AuxNs619.aux_sym_4990 g R₀) :
    aux_sym_9563 9 R₀ (aux_sym_4729.AuxNs619.auxDef_6422 S D g) := by
  obtain ⟨M, m₀, hM, d₀, -, a1, -⟩ := z₀.aux_sym_5807
  obtain ⟨ζ, ⟨aux_sym_2279, mk⟩, z₁⟩ : ∃ ζ, aux_sym_4729.AuxNs619.auxDef_6282 g ζ ∧ Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * M ^ 2 := ⟨_, aux_lem_23992 hM (dvd_trans ⟨4, rfl⟩ d₀) a1,
    aux_sym_4729.AuxNs619.aux_sym_53 (by exact_mod_cast aux_sym_9078.aux_sym_7320.aux_lem_30912 (n := 2 * M ^ 2) (by positivity)) (by positivity)⟩
  obtain ⟨_, aux_sym_8374⟩ := aux_sym_8374 D g
  have := adjoin.finiteDimensional aux_sym_2279
  refine ⟨Module.finrank ℚ ℚ⟮ζ⟯, z₁.trans (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), fun y U ρ τ i un k hk => ?_⟩
  have := hk.2.1
  refine ⟨ℚ⟮ζ⟯ ⊔ k, le_sup_right, inferInstance, finrank_sup_le _ k, fun σ s => ?_⟩
  obtain ⟨u, mu⟩ := (aux_sym_8421 D _ k y hk).2.1 σ fun a m => s a (le_sup_right (b := k) m)
  obtain ⟨τ', v, mv, aux_sym_10146⟩ := mk σ (s _ (le_sup_left (b := k) (mem_adjoin_simple_self _ _))) τ un.re.2.1
  obtain ⟨U', ρ', re, aux_sym_741, d, p, H⟩ := aux_sym_5923 S D g U ρ σ y y u τ τ' v un.re mu mv aux_sym_10146
  obtain ⟨u', mu', aux_sym_6253⟩ := (S.C D).inv _ _ _ _ mu
  obtain ⟨⟨v', h_step_56152, aux_sym_1850⟩, en⟩ := a3 g σ τ τ' v mv
  choose V aux_sym_9435 aux_sym_5670 _ using fun (l : ℕ) (_ : Fact l.Prime) => matrix_mem_lem_9 l mv.aux_sym_6375 h_step_56152.aux_sym_6375 aux_sym_1850
  choose w aux_sym_3055 aux_sym_2416 aux_sym_9490 using fun (l : ℕ) (_ : Fact l.Prime) =>
    matrix_mem_lem_9 l ((S.C D).wf _ _ _ _ mu).2.2.2.1 ((S.C D).wf _ _ _ _ mu').2.2.2.1 aux_sym_6253
  have c1 := aux_sym_5630 _ _ _ _ _ _ mu un.re.1
  have c2 := aux_sym_5630 _ _ _ _ _ _ mu' un.re.1
  have f := Nat.fact_prime_two
  have le : U ≤ U' := fun x m => mem_of_submodule_lem_114 (K := ℚ_[2]) (by
    have := aux_sym_1814 (aux_sym_2416 2 f) aux_sym_741 _ (aux_sym_1814 (aux_sym_9490 2 f) c2 _ (Submodule.subset_span ⟨x, m, rfl⟩))
    rwa [mulVec_mulVec, Units.mul_inv, one_mulVec] at this)
  obtain ⟨γ, hγ⟩ := aux_sym_138 (V 2 f)
  have k : ∀ b ∈ aux_sym_4879 U ρ i, (∀ l h, (V l h).1 * aux_sym_4055 _ b = aux_sym_4055 _ (γ.1 * b * γ⁻¹.1) * (V l h).1) ∧
      aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_4055 ℝ (γ.1 * b * γ⁻¹.1) := fun b m => by
    obtain ⟨b', aux_sym_5336, aux_sym_5555⟩ := en b ((aux_sym_8374 y U ρ τ i un).aux_sym_519 b m).1.symm
    rw [hγ b b' (aux_sym_3262 (aux_sym_5670 2 f) aux_sym_5336)]
    exact ⟨fun l h => aux_sym_3262 (aux_sym_5670 l h) aux_sym_5336, aux_sym_5555.symm⟩
  refine ⟨⟨τ', ρ', γ, fun l h => V l h, fun l h => w l h, ⟨un.re.1, re.2.1, re.2.2.1.mono le,
    fun x m => ⟨(re.2.2.2.1 x (le m)).1, fun x' m' => (re.2.2.2.1 x (le m)).2 x' (le m')⟩,
    re.2.2.2.2.imp fun r h => ⟨h.1, fun x m => h.2 x (Submodule.span_mono (Set.image_mono le) m)⟩⟩,
    fun b m => ⟨(k b m).2, (hγ _ _ ?_).symm⟩, fun l h => ⟨aux_sym_9435 l h, aux_sym_3055 l h⟩, fun l h b m => (k b m).1 l h,
    fun l h x m => ⟨⟨aux_sym_1814 (aux_sym_2416 l h) c1 x m, aux_sym_1814 (aux_sym_9490 l h) c2 x m⟩, aux_sym_10462 (aux_sym_2416 l h) (aux_sym_5670 l h) aux_sym_741 p H x m⟩⟩, v, mv⟩
  have e : aux_sym_92 (V 2 f)⁻¹.1 * aux_sym_92 (V 2 f).1 = 1 := by rw [← aux_lem_10103, Units.mul_inv, aux_lem_22058]
  rw [aux_eq_lem_12815, aux_eq_lem_12815, ← one_mul ((V 2 f).1 * _), ← one_mul (aux_sym_92 _ * (V 2 f).1), ← e, mul_assoc, mul_assoc, ← mul_assoc (aux_sym_92 (V 2 f).1),
    aux_sym_5619 mv (aux_sym_5670 2 f), ← mul_assoc (aux_sym_92 (V 2 f).1), aux_eq_lem_2801 ((k b m).1 2 f) rfl rfl, mul_assoc]
end aux_sym_6671.aux_sym_4958.AuxNs2526
end
end
