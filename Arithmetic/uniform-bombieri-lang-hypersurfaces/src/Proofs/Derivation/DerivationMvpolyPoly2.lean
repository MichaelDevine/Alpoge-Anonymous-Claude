import Proofs.MvPolynomial.MvpolyPolyRingHom44

noncomputable section

open MvPolynomial

namespace aux_sym_5167.AuxNs5459

namespace DerivationMvpolyNs32

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def mvpolyPolySumDef_8 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem eq_of_mvpoly_poly_lem_18 (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolySumDef_8 j (S + T) = mvpolyPolySumDef_8 j S + mvpolyPolySumDef_8 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem mvpoly_poly_eq_lem_63 (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    mvpolyPolySumDef_8 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem eq_of_mvpoly_poly_lem_8 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t (S + T) = auxDef_7241 ξ t S + auxDef_7241 ξ t T := by
  simp [← eq_of_mvpoly_poly_lem_56]

theorem poly_aeval_eq_of_mvpoly_lem_5 (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    auxDef_7241 ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [auxDef_7241]

theorem aeval_eq_of_derivation_lem_3 {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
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

theorem poly_of_derivation_mvpoly_lem {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (auxDef_7241 ξ t S) =
      auxDef_7241 ξ t (mvpolyPolySumDef_8 j S) + auxDef_7241 ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [eq_of_mvpoly_poly_lem_8, map_add, eq_of_mvpoly_poly_lem_18, hS, hT]
    ring
  | monomial m a =>
    simp only [poly_aeval_eq_of_mvpoly_lem_5, mvpoly_poly_eq_lem_63, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, aeval_eq_of_derivation_lem_3 D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem poly_aeval_eq_of_mvpoly_lem_12 (p : AuxStruct22 n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    auxDef_11006 p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [auxDef_11006]

theorem poly_aeval_eq_of_mvpoly_lem_24 (p : AuxStruct22 n × ℂ) (a : MvPolynomial (Fin n) k) :
    auxDef_11006 p (Polynomial.C a) = aeval p.1 a := by
  simp [auxDef_11006]

theorem mvpoly_complex_eq_lem_25 (j : Fin n) (a : MvPolynomial (Fin n) k) (y : AuxStruct22 n) :
    ∃ L : AuxStruct22 n →L[ℂ] ℂ, HasFDerivAt (fun z : AuxStruct22 n => aeval z a) L y ∧
      L (aux_decl_1015 j) = aeval y (pderiv j a) := by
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
    have hX : HasFDerivAt (fun z : AuxStruct22 n => z i)
        (ContinuousLinearMap.proj i : AuxStruct22 n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [aux_decl_1015]
      · simp [aux_decl_1015, hij]

theorem poly_complex_eq_of_mvpoly_lem_3 (j : Fin n) {g : AuxStruct22 n → ℂ} {g' : AuxStruct22 n →L[ℂ] ℂ} {y : AuxStruct22 n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : AuxStruct22 n →L[ℂ] ℂ, HasFDerivAt (fun z : AuxStruct22 n => auxDef_11006 (z, g z) S) L y ∧
      L (aux_decl_1015 j) = auxDef_11006 (y, g y) (mvpolyPolySumDef_8 j S) +
        auxDef_11006 (y, g y) (Polynomial.derivative S) * g' (aux_decl_1015 j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, eq_of_mvpoly_poly_lem_18, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := mvpoly_complex_eq_lem_25 j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [poly_aeval_eq_of_mvpoly_lem_12]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, mvpoly_poly_eq_lem_63,
        Polynomial.derivative_monomial, poly_aeval_eq_of_mvpoly_lem_12, map_mul, map_natCast]
      ring

end DerivationMvpolyNs32

open DerivationMvpolyNs32 in
theorem aux_lem_25288 : derivationMvpolyPolyDef_3 := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' aux_sym_5944 hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id aux_sym_5944
  have hp : (y, τ y) ∈ Z.aux_sym_8060 := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have h_step_443 : ∀ z : AuxStruct22 n, eval z Z.aux_sym_8326 = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have aux_sym_6647 : ∀ z ∈ U, auxDef_11006 (z, τ z) P = 0 := fun z hz => by
    rw [eq_of_mvpoly_poly_lem_27, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : auxDef_7241 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_step_42762 := poly_of_derivation_mvpoly_lem t D hD P
  rw [hPK, map_zero] at h_step_42762
  have e₁ : D (aeval ξ Δ * s) = D (auxDef_7241 ξ t S) := by rw [hS]
  rw [Derivation.leibniz, poly_of_derivation_mvpoly_lem t D hD S, aeval_eq_of_derivation_lem_3 D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : ringHomDef_45 ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      ringHomDef_45 ξ t (Polynomial.C Δ * Polynomial.derivative P * mvpolyPolySumDef_8 j S -
        Polynomial.C Δ * Polynomial.derivative S * mvpolyPolySumDef_8 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, eq_of_mvpoly_poly_lem_56, poly_aeval_eq_of_mvpoly_lem_7, hS', hS]
    linear_combination (aeval ξ Δ * auxDef_7241 ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * auxDef_7241 ξ t (Polynomial.derivative S)) * h_step_42762
  have aux_sym_2202 := aux_sym_5944.eq_of_mvpoly_poly_lem_49 key hp
  simp only [map_mul, map_sub, poly_aeval_eq_of_mvpoly_lem_24] at aux_sym_2202
  have h_step_37387 : aeval y Δ ≠ 0 := by
    rw [← h_step_443]
    exact hp.2
  have h_step_36419 : auxDef_11006 (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (auxDef_11006 (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, poly_aeval_eq_of_mvpoly_lem_24, aux_sym_6647 y hy, h0, mul_zero, add_zero] at this
    exact h_step_37387 this.symm
  obtain ⟨aux_sym_7822, hLP, h_step_21452⟩ := poly_complex_eq_of_mvpoly_lem_3 j hτ P
  have h_step_759 : aux_sym_7822 = 0 := by
    have aux_sym_398 : (fun z : AuxStruct22 n => auxDef_11006 (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) aux_sym_6647
    exact (hLP.congr_of_eventuallyEq aux_sym_398.symm).unique (hasFDerivAt_const 0 y)
  rw [h_step_759, zero_apply] at h_step_21452
  obtain ⟨aux_sym_2153, h_step_8232, h_step_52866⟩ := poly_complex_eq_of_mvpoly_lem_3 j hτ S
  obtain ⟨h_step_53331, h_step_7600, h_step_43990⟩ := mvpoly_complex_eq_lem_25 j Δ y
  have h_step_55675 : (fun z => aux_sym_636 (aux_sym_4501 S) (z, τ z) / eval z Z.aux_sym_8326) =
      fun z => auxDef_11006 (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← eq_of_mvpoly_poly_lem_27, h_step_443, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv h_step_37387).comp y h_step_7600
  have hq : HasFDerivAt (fun z => auxDef_11006 (z, τ z) S * (aeval z Δ)⁻¹) _ y := h_step_8232.mul hinv
  rw [h_step_55675, hq.fderiv, ← eq_of_mvpoly_poly_lem_27, h_step_443]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, h_step_52866, h_step_43990]
  have h₂ : auxDef_11006 (y, τ y) S' * aeval y Δ = (auxDef_11006 (y, τ y) (mvpolyPolySumDef_8 j S) +
      auxDef_11006 (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (aux_decl_1015 j)) * aeval y Δ -
      auxDef_11006 (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ h_step_36419
    linear_combination aux_sym_2202 + aeval y Δ * auxDef_11006 (y, τ y) (Polynomial.derivative S) * h_step_21452
  field_simp
  linear_combination -h₂

end aux_sym_5167.AuxNs5459
