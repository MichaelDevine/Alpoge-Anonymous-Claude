module
public import Proofs.AbelianHeights.CorollariesConvexMeasure76
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExistsPart3

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem abelian_heights_prop_of_prime_zmod_lem_2 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : IsZmodPropPred20 (W.map σ) p e)
    (h_mem_hyp_3948 : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    IsZmodExistsPred10 (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have h_step_hyp_19388 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_step_hyp_19388, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, IsAbelianHeightsExistsPred162 ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 hU hF W σ hΔ hp.pos hxy hT
      exact abelian_heights_exists_lem_24 ι hρ hxy hx hy
  have h_step_hyp_45388 : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (h_step_hyp_45388 v)
  let e₀ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      inj_eq_lem_336 ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, IsAbelianHeightsExistsPred162 ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := he.2 (IsAbelianHeightsExistsPred162 ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, inj_eq_lem_336 ι hρ (by rw [he₀, core_arithmetic_eq_lem_15176])⟩
  · obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 ι (ι.comp (g : L →+* L))
    have h_step_hyp_33666 : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← h_step_hyp_19388]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact h_step_hyp_33666 (f x)
    obtain ⟨c, hc⟩ := h_mem_hyp_3948 τ hW h_step_hyp_33666
    refine ⟨c, fun v => inj_eq_lem_336 ι hρ ?_⟩
    rw [← abelian_heights_eq_lem_2900 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end Corollaries
