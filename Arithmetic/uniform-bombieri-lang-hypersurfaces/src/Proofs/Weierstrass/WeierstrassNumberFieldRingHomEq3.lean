module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.NumberField.NumberFieldRingHomAlgHom11
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

private theorem eq_of_weierstrass_ring_hom_lem_23 {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    auxDef_8265 τ h (auxDef_8265 ι hW P) = auxDef_8265 ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change auxDef_8265 τ h (auxDef_8265 ι hW 0) = auxDef_8265 ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 ι hW hxy
    obtain ⟨h₂, e₂⟩ := aux_eq_lem_948 τ h h₁
    obtain ⟨h₃, e₃⟩ := aux_eq_lem_948 ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem of_weierstrass_number_field_lem_10 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    weierstrassZmodComplexDef_5 (W.map σ) p ((auxDef_8265 ι hW).comp e) := by
  refine ⟨(aux_injective_lem_246 ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := aux_lem_7691 hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (aux_lem_1235 ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (aux_lem_1235 ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 ι hW h₀
  have hP : auxDef_8265 ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    aux_injective_lem_246 ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem ring_hom_zmod_eq_of_weierstrass_lem (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_step_12010 : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : auxDef_14281 W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      weierstrassZmodComplexDef_5 (W₁.map σ) p e₁ ∧ weierstrassZmodComplexDef_5 (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, auxDef_8265 (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          auxDef_8265 (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(auxDef_8265 ι (hW W₁)).comp e₁, (auxDef_8265 ι (hW W₂)).comp e₂,
    of_weierstrass_number_field_lem_10 hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    of_weierstrass_number_field_lem_10 hU hF W₂ h_step_12010 σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := alg_hom_eq_of_number_field_ring_hom_lem σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [eq_of_weierstrass_ring_hom_lem_23 W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [eq_of_weierstrass_ring_hom_lem_23 W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (aux_injective_lem_246 ι (hW W₁) hab))

end AuxNs3019
