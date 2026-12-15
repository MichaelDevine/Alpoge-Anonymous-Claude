import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix NumberField Height Module PolynomialRingsNs1366

namespace AbelianHeightsNs248

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ}

theorem abelian_heights_eq_lem_1818 {r : ℕ} {F : V (Fin g) → ℂ} (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    MatrixLinearNs1424 X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ matrix_linear_eq_lem_756 h.1 _, fun l hl => by rw [e, matrix_linear_eq_lem_10302, ← core_arithmetic_lt_lem_812, h.2 _ (nsmul_mem hl ν)]⟩

theorem abelian_heights_prop_lem_432 {σ : Γ} {a : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ a a) {ν : ℕ} (h_step_hyp_23374 : ν ≠ 0) :
    X.IsArtinGaloisExistsPred326 σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, inf_place_fld_8, e⟩ := h (r * ν) (mul_ne_zero r₀ h_step_hyp_23374) (hr.mul_right ν)
  refine ⟨κ, inf_place_fld_8, fun F F' hF hF' c => ?_⟩
  have c' : CoreArithmeticNs1308 σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.tensorLiouvilleDef_6 ν one_ne_zero
  have := e _ _ (abelian_heights_eq_lem_1818 hF ν) (abelian_heights_eq_lem_1818 hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem polynomial_rings_prop_lem_1832 {a : V (Fin g)} (h : X.ConvexMeasureFixedNs a) {ν : ℕ} (h_step_hyp_23374 : ν ≠ 0) : X.ConvexMeasureFixedNs (ν • a) :=
  fun σ => abelian_heights_prop_lem_432 (h σ) h_step_hyp_23374

theorem abelian_heights_prop_lem_142 (hU : MatrixLinearNs1326) {a a' : V (Fin g)} (h : X.ConvexMeasureFixedNs a) {ν : ℕ} (h_step_hyp_23374 : ν ≠ 0)
    (hp : ν • a - a' ∈ X.matrixMatrixDef_12) : X.ConvexMeasureFixedNs a' := fun σ => by
  have m : a' - ν • a ∈ X.matrixMatrixDef_12 := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (abelian_heights_prop_lem_432 (h σ) h_step_hyp_23374) m).2 m

theorem abelian_heights_prop_lem_48 {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.matrixMatrixDef_12)
    {i : L →+* ℂ} {y : ι → L} (h : PolynomialRingsRepresentsNs i y (G · x)) : PolynomialRingsRepresentsNs i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := PolynomialRingsNs1366.matrix_iff_lem_8.1 hp
  obtain ⟨κ, inf_place_fld_8, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + linear_recurrence_eq_of_computable_lem l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) x), PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [mvpoly_poly_eq_lem_4] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) inf_place_fld_8, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem abelian_heights_le_lem_692 (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem abelian_heights_le_lem_440 (hC : CoreArithmeticNs152) {a : V (Fin g)} {η : ℝ} (ha : X.ConvexMeasureFixedNs a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.MatrixLinearNs2140 r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : IsLogHeightFinrankMatrixEventuallyPred F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (polynomial_rings_prop_lem_1832 ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem abelian_heights_prop_lem_564 (hH : ArtinGaloisNs808) (hC : CoreArithmeticNs152) {a : V (Fin g)} {η : ℝ} (ha : X.ConvexMeasureFixedNs a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.MatrixLinearNs2140 r F) (hG : X.MatrixLinearNs2140 s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : IsLogHeightFinrankMatrixEventuallyPred F a (r ^ 2 * η)) : IsLogHeightFinrankMatrixEventuallyPred G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, abelian_heights_le_lem_692 c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (polynomial_rings_prop_lem_1832 ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have artin_galois_eq_lem_2998 := hj L i x hx
  have h_log_height_le_hyp_24 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have h_eq_hyp_1248 := le_of_mul_le_mul_left h_log_height_le_hyp_24 r₀
  have h_finrank_lt_hyp_12 : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ h_finrank_lt_hyp_12] at this
  linarith

theorem abelian_heights_prop_lem_160 (hH : ArtinGaloisNs808) (hC : CoreArithmeticNs152) {a : V (Fin g)} {η : ℝ} (ha : X.ConvexMeasureFixedNs a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.MatrixLinearNs2140 r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : IsLogHeightFinrankMatrixEventuallyPred F a (r ^ 2 * η)) : X.AbelianHeightsNs536 a η :=
  ⟨abelian_heights_le_lem_440 hC ha hΓ hF hz hg, fun _ _ _ _ hG => abelian_heights_prop_lem_564 hH hC ha hΓ hF hG hz hg⟩

theorem abelian_heights_prop_lem_292 {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (h_step_hyp_23374 : ν ≠ 0) (hp : ν • a - a' ∈ X.matrixMatrixDef_12)
    (h : X.AbelianHeightsNs536 a η) : X.AbelianHeightsNs536 a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h_step_hyp_23374)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have h_le_hyp_6772 : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero h_step_hyp_23374))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ h_le_hyp_6772 L i y (e ▸ abelian_heights_prop_lem_48 hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end AbelianHeightsNs248

open AbelianHeightsNs248 in
theorem abelian_heights_eq_lem_210 : MatrixLinearNs1326 → ArtinGaloisNs808 → CoreArithmeticNs152 → AbelianHeightsNs248 := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => abelian_heights_prop_lem_160 hH hC ha hΓ hF hz hg,
    fun _ _ h_step_hyp_23374 hp => ⟨abelian_heights_prop_lem_142 hU ha h_step_hyp_23374 hp, abelian_heights_prop_lem_292 h_step_hyp_23374 hp⟩⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
