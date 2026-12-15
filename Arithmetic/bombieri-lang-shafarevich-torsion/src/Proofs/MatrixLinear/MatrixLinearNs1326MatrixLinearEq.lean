import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8

namespace CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs1326

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem matrix_linear_eq_of_matrix_lem_232 (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : convex_measure_exists_lem_240 Ω (x - y) = convex_measure_exists_lem_240 Ω x - convex_measure_exists_lem_240 Ω y := by
  have c (u v : Fin g → ℝ) : artinGaloisDef_132 (u - v) = artinGaloisDef_132 u - artinGaloisDef_132 v := funext fun i => by simp [artinGaloisDef_132]
  simp only [convex_measure_exists_lem_240, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem matrix_linear_eq_lem_7336 (h : MatrixLinearNs1424 X.Ω X.lattice q F) {l : PolynomialRingsStruct384 (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + linear_recurrence_eq_of_computable_lem l) = (ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, mvpoly_poly_eq_lem_4, inv_mul_cancel_left₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)]

theorem matrix_linear_prop_lem_898 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F)
    (h' : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F') (c : CoreArithmeticNs1308 (σ⁻¹).1 (X.action σ⁻¹) F F') :
    CoreArithmeticNs1308 σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := matrix_linear_exists_lem_1342 σ r₀ hr h'
  have t := core_arithmetic_prop_lem_1206 h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [core_arithmetic_eq_lem_19078 h'' h t (core_arithmetic_eq_lem_10400 h)] at c'

theorem supp_exists_of_mvpoly_poly_lem_22 (r₀ : r ≠ 0) (hr : Even r) (h : MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F') :
    ∃ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F ∧ CoreArithmeticNs1308 σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := matrix_linear_exists_lem_1342 σ⁻¹ r₀ hr h
  exact ⟨F, hF, matrix_linear_prop_lem_898 r₀ hr h hF c⟩

theorem matrix_linear_prop_lem_670 {a a' p p' : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ a a') (hp : p ∈ X.matrixMatrixDef_12)
    (hp' : p' ∈ X.matrixMatrixDef_12) : X.IsArtinGaloisExistsPred326 σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.1 hp
  obtain ⟨l', hl', rfl⟩ := CoreArithmeticNs2522.PolynomialRingsNs1366.matrix_iff_lem_8.1 hp'
  intro r r₀ hr
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (linear_recurrence_eq_of_computable_lem l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _))) inf_place_fld_8) (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _),
    fun F F' hF hF' c => ?_⟩
  rw [matrix_linear_eq_lem_7336 hF hl, matrix_linear_eq_lem_7336 hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), mul_assoc]

theorem matrix_linear_mem_lem_2548 (hE : MatrixLinearNs1206) {b a' b' : V (Fin g)} (h : X.IsArtinGaloisExistsPred326 σ b a') (h' : X.IsArtinGaloisExistsPred326 σ b b') :
    b' - a' ∈ X.matrixMatrixDef_12 := by
  obtain ⟨m, ψ, f, Λ, span, emb, h_step_hyp_36832, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : MatrixLinearNs1424 X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := supp_exists_of_mvpoly_poly_lem_22 (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, h_step_hyp_23374, hν⟩ := hψ a'
  obtain ⟨ν', h_step_hyp_56612, hν'⟩ := hψ b'
  have fib : convex_measure_exists_lem_240 X.Ω a' - convex_measure_exists_lem_240 X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ h_step_hyp_23374]⟩
  rw [← matrix_linear_eq_of_matrix_lem_232, h_step_hyp_36832] at fib
  simpa using neg_mem fib

theorem factor_zeros_in_closed_ball {a a' : PolynomialRingsStruct384 (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    MatrixLinearNs1424 X.Ω X.lattice q F' → CoreArithmeticNs1308 σ.1 (X.action σ) F F' → σ.1 (F (linear_recurrence_eq_of_computable_lem a)) = c * F' (linear_recurrence_eq_of_computable_lem a') := by
  obtain ⟨n, n₀, hn⟩ := X.abs_ne_zero_of_finrank_lem a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := polynomial_rings_exists_lem_268 (X := X) σ m₁ a
  have h₁ := ConvexMeasureNs1152.polynomial_rings_eq_lem_88 m₁ (one_dvd _) h
  rw [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) (linear_recurrence_eq_of_computable_lem a')))⁻¹, inv_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), fun F F' h' c => ?_⟩
  rw [core_arithmetic_eq_lem_3816 h' c n₀ hn h, matrix_linear_eq_zero_lem_906, matrix_linear_eq_lem_7336 h' hl]

end CoreArithmeticNs2522.AbelianHeightsNs4.MatrixLinearNs1326

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs1366 MatrixLinearNs1326

theorem matrix_linear_eq_lem_13430 : MatrixLinearNs1206 → MatrixLinearNs1326 := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := matrix_linear_prop_lem_670 h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact matrix_linear_mem_lem_2548 hE s h'
  · have s := matrix_linear_prop_lem_670 h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := factor_zeros_in_closed_ball (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' val_lt_lem_128 => hc F F' h' val_lt_lem_128⟩
  · obtain ⟨κ, inf_place_fld_8, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero inf_place_fld_8), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (matrix_linear_prop_lem_898 r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ inf_place_fld_8]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end CoreArithmeticNs2522.AbelianHeightsNs4
