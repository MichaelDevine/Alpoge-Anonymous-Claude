import Proofs.PolynomialRings.HyperbolicMvpolyPoly444Part2

noncomputable section

open MvPolynomial

namespace Arithmetic2.Hyperbolic

namespace PolynomialRingsNs1696

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def mvpolyPolyMvpolyDef_318 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_488 (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyMvpolyDef_318 j (S + T) = mvpolyPolyMvpolyDef_318 j S + mvpolyPolyMvpolyDef_318 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem poly_deriv_eq_of_mvpoly_lem_48 (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    mvpolyPolyMvpolyDef_318 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_220 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (S + T) = mvpolyPolyDef_778 ξ t S + mvpolyPolyDef_778 ξ t T := by
  simp [← polynomial_rings_eq_of_mvpoly_poly_lem_1280]

theorem poly_eq_of_mvpoly_lem_26 (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_778 ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [mvpolyPolyDef_778]

theorem deriv_eq_of_mvpoly_poly_lem_214 {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem poly_deriv_eq_of_mvpoly_lem_28 {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (mvpolyPolyDef_778 ξ t S) =
      mvpolyPolyDef_778 ξ t (mvpolyPolyMvpolyDef_318 j S) + mvpolyPolyDef_778 ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_220, map_add, polynomial_rings_eq_of_mvpoly_poly_lem_488, hS, hT]
    ring
  | monomial m a =>
    simp only [poly_eq_of_mvpoly_lem_26, poly_deriv_eq_of_mvpoly_lem_48, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, deriv_eq_of_mvpoly_poly_lem_214 D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem poly_eq_of_mvpoly_lem_84 (p : Space2 n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_1128 p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [mvpolyPolyDef_1128]

theorem poly_eq_of_mvpoly_lem_156 (p : Space2 n × ℂ) (a : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_1128 p (Polynomial.C a) = aeval p.1 a := by
  simp [mvpolyPolyDef_1128]

theorem deriv_eq_of_mvpoly_poly_lem_136 (j : Fin n) (a : MvPolynomial (Fin n) k) (y : Space2 n) :
    ∃ L : Space2 n →L[ℂ] ℂ, HasFDerivAt (fun z : Space2 n => aeval z a) L y ∧
      L (convexMeasureDef_898 j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : Space2 n => z i)
        (ContinuousLinearMap.proj i : Space2 n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [convexMeasureDef_898]
      · simp [convexMeasureDef_898, hij]

theorem poly_deriv_eq_of_mvpoly_lem_70 (j : Fin n) {g : Space2 n → ℂ} {g' : Space2 n →L[ℂ] ℂ} {y : Space2 n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : Space2 n →L[ℂ] ℂ, HasFDerivAt (fun z : Space2 n => mvpolyPolyDef_1128 (z, g z) S) L y ∧
      L (convexMeasureDef_898 j) = mvpolyPolyDef_1128 (y, g y) (mvpolyPolyMvpolyDef_318 j S) +
        mvpolyPolyDef_1128 (y, g y) (Polynomial.derivative S) * g' (convexMeasureDef_898 j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, polynomial_rings_eq_of_mvpoly_poly_lem_488, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := deriv_eq_of_mvpoly_poly_lem_136 j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [poly_eq_of_mvpoly_lem_84]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, poly_deriv_eq_of_mvpoly_lem_48,
        Polynomial.derivative_monomial, poly_eq_of_mvpoly_lem_84, map_mul, map_natCast]
      ring

end PolynomialRingsNs1696

open PolynomialRingsNs1696 in
theorem polynomial_rings_eq_lem_5654 : MvpolyPolyDerivStruct42 := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' IsConvexMeasureExistsPred82 hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id IsConvexMeasureExistsPred82
  have hp : (y, τ y) ∈ Z.matrix_linear_nonempty_lem_12 := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have h_step_hyp_554 : ∀ z : Space2 n, eval z Z.matrix_linear_eq_lem_10600 = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have witt_subspace_eq_zero_lem_174 : ∀ z ∈ U, mvpolyPolyDef_1128 (z, τ z) P = 0 := fun z hz => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_610, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : mvpolyPolyDef_778 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_eq_hyp_7458 := poly_deriv_eq_of_mvpoly_lem_28 t D hD P
  rw [hPK, map_zero] at h_eq_hyp_7458
  have e₁ : D (aeval ξ Δ * s) = D (mvpolyPolyDef_778 ξ t S) := by rw [hS]
  rw [Derivation.leibniz, poly_deriv_eq_of_mvpoly_lem_28 t D hD S, deriv_eq_of_mvpoly_poly_lem_214 D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : mvpolyPolyDef_444 ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      mvpolyPolyDef_444 ξ t (Polynomial.C Δ * Polynomial.derivative P * mvpolyPolyMvpolyDef_318 j S -
        Polynomial.C Δ * Polynomial.derivative S * mvpolyPolyMvpolyDef_318 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, polynomial_rings_eq_of_mvpoly_poly_lem_1280, poly_eq_of_mvpoly_lem_40, hS', hS]
    linear_combination (aeval ξ Δ * mvpolyPolyDef_778 ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * mvpolyPolyDef_778 ξ t (Polynomial.derivative S)) * h_eq_hyp_7458
  have matrix_linear_exists_lem_288 := IsConvexMeasureExistsPred82.polynomial_rings_eq_of_mvpoly_poly_lem_1086 key hp
  simp only [map_mul, map_sub, poly_eq_of_mvpoly_lem_156] at matrix_linear_exists_lem_288
  have h_ne_zero_hyp_1348 : aeval y Δ ≠ 0 := by
    rw [← h_step_hyp_554]
    exact hp.2
  have h_step_hyp_41254 : mvpolyPolyDef_1128 (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (mvpolyPolyDef_1128 (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, poly_eq_of_mvpoly_lem_156, witt_subspace_eq_zero_lem_174 y hy, h0, mul_zero, add_zero] at this
    exact h_ne_zero_hyp_1348 this.symm
  obtain ⟨IsMatrixLinearIffPred88, hLP, h_step_hyp_24216⟩ := poly_deriv_eq_of_mvpoly_lem_70 j hτ P
  have h_step_hyp_920 : IsMatrixLinearIffPred88 = 0 := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z : Space2 n => mvpolyPolyDef_1128 (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) witt_subspace_eq_zero_lem_174
    exact (hLP.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12.symm).unique (hasFDerivAt_const 0 y)
  rw [h_step_hyp_920, zero_apply] at h_step_hyp_24216
  obtain ⟨matrixLinearDef_298, h_finrank_le_hyp_28, h_step_hyp_59744⟩ := poly_deriv_eq_of_mvpoly_lem_70 j hτ S
  obtain ⟨h_step_hyp_60254, h_step_hyp_8636, h_step_hyp_49686⟩ := deriv_eq_of_mvpoly_poly_lem_136 j Δ y
  have h_eq_hyp_9734 : (fun z => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 S) (z, τ z) / eval z Z.matrix_linear_eq_lem_10600) =
      fun z => mvpolyPolyDef_1128 (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_610, h_step_hyp_554, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv h_ne_zero_hyp_1348).comp y h_step_hyp_8636
  have hq : HasFDerivAt (fun z => mvpolyPolyDef_1128 (z, τ z) S * (aeval z Δ)⁻¹) _ y := h_finrank_le_hyp_28.mul hinv
  rw [h_eq_hyp_9734, hq.fderiv, ← polynomial_rings_eq_of_mvpoly_poly_lem_610, h_step_hyp_554]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, h_step_hyp_59744, h_step_hyp_49686]
  have h₂ : mvpolyPolyDef_1128 (y, τ y) S' * aeval y Δ = (mvpolyPolyDef_1128 (y, τ y) (mvpolyPolyMvpolyDef_318 j S) +
      mvpolyPolyDef_1128 (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (convexMeasureDef_898 j)) * aeval y Δ -
      mvpolyPolyDef_1128 (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ h_step_hyp_41254
    linear_combination matrix_linear_exists_lem_288 + aeval y Δ * mvpolyPolyDef_1128 (y, τ y) (Polynomial.derivative S) * h_step_hyp_24216
  field_simp
  linear_combination -h₂

end Arithmetic2.Hyperbolic
