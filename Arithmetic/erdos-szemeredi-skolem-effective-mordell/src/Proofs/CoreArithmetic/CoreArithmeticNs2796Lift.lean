import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1650WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesNs450
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticNs2670

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}
variable {T : PolynomialRingsStruct384 (CoreArithmeticNs2670 (Fin g)) ≃ₗ[ℚ] PolynomialRingsStruct384 (CoreArithmeticNs2670 (Fin g))} {l : ℕ}

theorem CoreArithmeticNs1934.lift (h : CoreArithmeticNs1276 A X π) (z : CoreArithmeticNs1934 π.ker T l) {γ : CoreArithmeticNs92 K} (f : SchemesCurvesNs450 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (IsMatrixSumEqPred2 a b)) = ε (IsMatrixSumEqPred2 (U a) (U b))) →
      ∀ a, 8 • a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ → T.symm (coreArithmeticDef_856 (fun _ : Fin 8 => U) (T a)) - a ∈ PolynomialRingsNs410.MatrixLinearNs2444 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_step_hyp_22606 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (core_arithmetic_eq_lem_24736 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, core_arithmetic_eq_lem_15634, core_arithmetic_eq_lem_15634, map_nsmul T,
      map_nsmul (matrix_linear_iff_of_submodule_lem_24 i), hy]
  · obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_780 (m := 8) (by decide) x
    exact hy x ▸ h_step_hyp_22606 x q
  obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_780 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (core_arithmetic_exists_lem_376 fun w p => by
      simpa only [core_arithmetic_exists_lem_688, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := core_arithmetic_exists_lem_780 c0 b
  have mvpoly_poly_eq_lem_1986 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.combinatorics_graph_eq_lem_462 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, mvpoly_poly_eq_lem_1986⟩)
  rw [← hs, ← map_nsmul] at mvpoly_poly_eq_lem_1986
  have abelianHeightsDef_260 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl mvpoly_poly_eq_lem_1986)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_lem_780 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (k₁ (u1 x1)) (k₁ abelianHeightsDef_260)
  obtain ⟨z₂, e₂⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 (k₁ x1) (k₁ abelianHeightsDef_260)
  obtain ⟨z₃, e₃⟩ := q _ (h_step_hyp_22606 v (core_arithmetic_eq_lem_15176 ▸ mvpoly_poly_eq_lem_1986))
  obtain ⟨h_le_hyp_1426, e₄⟩ := q _ mvpoly_poly_eq_lem_1986
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 mvpoly_poly_eq_lem_1986)
  have e₆ : IsMatrixSumEqPred2 x (c • s) = h_le_hyp_1426 * (1 / 8) := by
    rw [← e₄, core_arithmetic_exists_lem_688 (8 • x), map_nsmul (coreArithmeticDef_1346 _), LinearMap.smul_apply, nsmul_eq_mul, core_arithmetic_exists_lem_688]
    ring
  rw [e₆, (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_312 t _ _).1, map_zpow₀, f.2, ← (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_312 t _ _).1, ← e₆] at e₅
  have e₇ : ε (IsMatrixSumEqPred2 (U x) (U (c • s)) - IsMatrixSumEqPred2 x (c • s)) = 1 := mul_right_cancel₀ (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_312 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_le_hyp_2404, e₈⟩ := (core_arithmetic_ne_zero_lem_296 _).1 ((X.finrankDef_12.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_eq_hyp_4348 := congrArg (fun w => IsMatrixSumEqPred2 x (U w - w)) core_arithmetic_eq_lem_15176
  refine ⟨z₁ - z₂ - z₃ + h_le_hyp_2404, ?_⟩
  simp only [hy]
  simp only [core_arithmetic_exists_lem_688, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_eq_hyp_4348 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_eq_hyp_4348 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_eq_hyp_4348

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
