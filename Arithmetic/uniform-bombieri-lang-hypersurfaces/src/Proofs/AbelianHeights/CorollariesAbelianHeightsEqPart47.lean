module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic3240
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

private theorem abelian_heights_eq_lem_2900 {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    IsAbelianHeightsExistsPred162 τ h (IsAbelianHeightsExistsPred162 ι hW P) = IsAbelianHeightsExistsPred162 ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change IsAbelianHeightsExistsPred162 τ h (IsAbelianHeightsExistsPred162 ι hW 0) = IsAbelianHeightsExistsPred162 ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 ι hW hxy
    obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_148 τ h h₁
    obtain ⟨h₃, e₃⟩ := abelian_heights_eq_lem_148 ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem abelian_heights_prop_of_prime_inj_lem_4 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    IsZmodPropPred20 (W.map σ) p ((IsAbelianHeightsExistsPred162 ι hW).comp e) := by
  refine ⟨(inj_eq_lem_336 ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (artin_galois_mem_of_ideal_lem_2 ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (artin_galois_mem_of_ideal_lem_2 ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 ι hW h₀
  have hP : IsAbelianHeightsExistsPred162 ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    inj_eq_lem_336 ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem zmod_exists_of_prime_lem_6 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : IsCoreArithmeticPropPred94 W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      IsZmodPropPred20 (W₁.map σ) p e₁ ∧ IsZmodPropPred20 (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(IsAbelianHeightsExistsPred162 ι (hW W₁)).comp e₁, (IsAbelianHeightsExistsPred162 ι (hW W₂)).comp e₂,
    abelian_heights_prop_of_prime_inj_lem_4 hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    abelian_heights_prop_of_prime_inj_lem_4 hU hF W₂ h_ne_zero_hyp_408 σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_6998 σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [abelian_heights_eq_lem_2900 W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [abelian_heights_eq_lem_2900 W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (inj_eq_lem_336 ι (hW W₁) hab))

end Corollaries
