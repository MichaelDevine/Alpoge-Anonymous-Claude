import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234
import Proofs.CoreArithmetic.AbelianHeightsNs122AbelianHeightsLe

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)

namespace AbelianHeightsNs122

theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => log_height_le_lem_88 (c k)]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic2.V.EffectiveForm.Bounded2 g P) (hg : g ≤ g') :
    Arithmetic2.V.EffectiveForm.Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem polynomial_rings_le_lem_1326 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : PolynomialRingsNs116 σ r} {g g' : ℕ} (h : 𝓛.PolynomialRingsNs10 g)
    (hg : g ≤ g') : 𝓛.PolynomialRingsNs10 g' :=
  ⟨h.1.trans hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.1 i) hg, fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2.2 i) hg⟩

theorem abelian_heights_prop_lem_492 {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') (hr : r ≤ r') : IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, hH, IsPolyCoeffNatDegLePred6, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, hH, IsPolyCoeffNatDegLePred6.trans he, fun α => (hc α).trans hr, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

theorem abelian_heights_prop_lem_76 {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : IsMvpolyPolyExistsPred246 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem lin_indep_prop_of_matrix_lem_4 {k : Type} [Field k] {d : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (core_arithmetic_eq_lem_15176 : IsDerivSumMatrixEqZeroPred 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_lem_15176.1, Pi.zero_apply] at h0
  simpa using h0

theorem abelian_heights_le_lem_226 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (h_lt_hyp_1466 : 0 ≤ J) (core_arithmetic_eq_lem_15176 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have h_ne_zero_hyp_1368 : 0 ≤ A := le_trans (div_nonneg h_lt_hyp_1466 (by positivity)) core_arithmetic_eq_lem_15176
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left h_ne_zero_hyp_1368 hs1
  have h_le_hyp_1738 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have h_le_hyp_9172 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sum_le_of_card_lem_6 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (h_abs_hyp_36 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (matrix_eq_zero_lem_168 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have h_card_le_hyp_198 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have prop_fld_1538 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have val_fld_1626 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right h_card_le_hyp_198 prop_fld_1538
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem abelian_heights_le_lem_786 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (matrix_eq_zero_lem_168 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast core_arithmetic_le_lem_4866 hG
  push_cast at h1 matrix_eq_zero_lem_168
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := matrix_eq_zero_lem_168

theorem abelian_heights_le_lem_1172 {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (matrix_eq_zero_lem_168 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast core_arithmetic_le_lem_2590 Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end AbelianHeightsNs122

theorem abelian_heights_le_lem_782 : MatrixLinearNs1966 := by
  intro val_fld_5846 prop_fld_480 h_step_hyp_44922 h_step_hyp_11562 h_step_hyp_24468 h_le_hyp_9776 h_finrank_le_hyp_18 h_step_hyp_22306 h_step_hyp_61142 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize h_step_hyp_42128 hs hL h_step_hyp_43232
    matrix_eq_zero_lem_168
  have h_le_hyp_4848 : 6 ≤ wittSubspaceDef_38 d := AbelianHeightsNs122.abelian_heights_le_lem_744 d
  have h_eq_hyp_7304 : 16 * d ^ 2 ≤ wittSubspaceDef_38 d := AbelianHeightsNs122.abelian_heights_le_lem_1006 d
  have h_le_hyp_88 : 4 * (n + 2) * wittSubspaceDef_38 d ≤ abelianHeightsDef_446 d n L := (AbelianHeightsNs122.abelian_heights_le_lem_334 d n L).2
  have hS0 : 0 ≤ mvpolyPolyIdealDef_30 (2 ^ 2 ^ abelianHeightsDef_446 d n L) k := le_trans zero_le_one ((val_fld_5846 k).2 _).1
  obtain ⟨h_step_hyp_7114, hJ1⟩ := AbelianHeightsNs122.abelian_heights_le_lem_1172 (AbelianHeightsNs122.mvpoly_poly_le_lem_62 c) hS0 matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, coeffDef_90 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact AbelianHeightsNs122.abelian_heights_prop_lem_76 (t := coeffDef_90 k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg h_lt_hyp_1466 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_44922 k d 𝓛 c _ h_step_hyp_42128
  obtain ⟨N, ξ, hN, hξ, h_eq_hyp_1620⟩ := h_step_hyp_22306 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) := le_max_left _ _
  have hg2 : wittSubspaceDef_38 d ≤ max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) := le_max_right _ _
  have hsize' := AbelianHeightsNs122.polynomial_rings_le_lem_1326 hsize hg1
  rcases h_step_hyp_11562 d k d _ N 𝓛 c _ v ξ le_rfl hsize' h_step_hyp_42128 core_arithmetic_eq_lem_15176 fun i => AbelianHeightsNs122.witt_subspace_prop_of_mvpoly_poly_lem_190 (hξ i) hg2 with
    hrel | h_mem_hyp_3662
  ·
    have h_step_hyp_24042 := AbelianHeightsNs122.core_arithmetic_le_lem_6584 prop_fld_480 d n L
    exact AbelianHeightsNs122.abelian_heights_prop_lem_492 hrel h_step_hyp_24042
      (AbelianHeightsNs122.abelian_heights_le_lem_786 h_step_hyp_24042 (by linarith [AbelianHeightsNs122.mvpoly_poly_le_lem_62 c]) hS0 matrix_eq_zero_lem_168)
  have hG := h_eq_hyp_1620 k F x₀ 𝓛.s v hd hx0 hx1 (AbelianHeightsNs122.lin_indep_prop_of_matrix_lem_4 core_arithmetic_eq_lem_15176) h_mem_hyp_3662
  obtain ⟨r, h_step_hyp_10992, c', x, V, A, f, hr, hsr, h_step_hyp_53912, h_step_hyp_22514, hc', h_le_hyp_8720, h_step_hyp_20650, hxf, hxP⟩ :=
    h_step_hyp_24468 k d _ (wittSubspaceDef_38 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' h_step_hyp_42128 core_arithmetic_eq_lem_15176 hξ hz
  have h_abs_le_hyp_124 : 2 * ((n : ℝ) + 2) * (wittSubspaceDef_38 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * wittSubspaceDef_38 d : ℕ) : ℝ) ≤ (abelianHeightsDef_446 d n L : ℝ) := by exact_mod_cast h_le_hyp_88
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (wittSubspaceDef_38 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d :=
    AbelianHeightsNs122.abelian_heights_le_lem_226 hs h_lt_hyp_1466 h_step_hyp_43232 h_abs_le_hyp_124
  have hG' : IsInfPlaceFinPlaceFinrankExistsPred4 x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine h_finrank_le_hyp_18 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0} => aeval (coeffDef_90 k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (coeffDef_90 k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have h_abs_hyp_36 : ∀ l, ht (x l) ≤ (wittSubspaceDef_38 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + wittSubspaceDef_38 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (h_le_hyp_9776 k F d x₀ hd).2 _ P hP
  have h_diff_on_diff_hyp_6 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * wittSubspaceDef_38 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := AbelianHeightsNs122.sum_le_of_card_lem_6 _ h_abs_hyp_36 hcard h_le_hyp_4848 h_eq_hyp_7304 hJ1
  have val_fld_1626 : 2 * wittSubspaceDef_38 d ≤ wittSubspaceDef_38 d ^ 3 := by
    have e : wittSubspaceDef_38 d ^ 3 = wittSubspaceDef_38 d * wittSubspaceDef_38 d * wittSubspaceDef_38 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul h_le_hyp_4848 h_le_hyp_4848))
  have hrel := h_step_hyp_61142 k (wittSubspaceDef_38 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r h_step_hyp_10992 c' x V A (ht x₀) (by omega)
    (AbelianHeightsNs122.abs_le_lem_356 d n L hL) hs hr (by omega) h_step_hyp_53912
    (AbelianHeightsNs122.polynomial_rings_le_lem_1326 h_step_hyp_22514 (AbelianHeightsNs122.core_arithmetic_le_lem_3058 d L)) h_le_hyp_8720 (by rw [hc']; exact matrix_eq_zero_lem_168) hsum hG'
  rw [h_step_hyp_20650] at hrel
  exact hrel

end Arithmetic2.RelativeForm
