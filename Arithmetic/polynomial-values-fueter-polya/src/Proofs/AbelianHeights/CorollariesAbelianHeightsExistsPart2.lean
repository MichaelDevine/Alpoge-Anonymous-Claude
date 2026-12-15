module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem abelian_heights_exists_lem_24 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, IsAbelianHeightsExistsPred162 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := artin_galois_mem_of_ideal_lem_2 ι hx
  obtain ⟨y', rfl⟩ := artin_galois_mem_of_ideal_lem_2 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem abelian_heights_eq_lem_2900 {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_step_hyp_28338 : ∀ x, τ (ι x) = ι (g x)) (P : SchemesCurvesStruct92 W) :
    IsAbelianHeightsExistsPred162 τ hτ (IsAbelianHeightsExistsPred162 ι hι P) = IsAbelianHeightsExistsPred162 ι hι (schemesCurvesDef_452 W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (schemesCurvesDef_452 W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 ι hι hxy
    obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_148 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, schemesCurvesDef_452 W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := abelian_heights_eq_lem_148 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨h_step_hyp_28338 x, h_step_hyp_28338 y⟩

theorem matrix_zmod_exists_of_prime_lem (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : IsMatrixZmodExistsPred4 W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, IsZmodPropPred20 (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have h_step_hyp_3464 : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_step_hyp_3464]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(IsAbelianHeightsExistsPred162 ι hρ).comp e₀, ⟨(inj_eq_lem_336 ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := abelian_heights_exists_lem_24 ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        inj_eq_lem_336 ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hr₀ P hpP
      exact ⟨v, by simp [core_arithmetic_eq_lem_15176, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 ι (ι.comp (g' : K →+* K))
    have h_step_hyp_54162 : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← h_step_hyp_3464]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, h_step_hyp_54162]
    refine ⟨τ, hW, h_step_hyp_54162, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [abelian_heights_eq_lem_2900 W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end Corollaries
