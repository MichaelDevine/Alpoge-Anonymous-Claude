module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem eq_of_weierstrass_ring_hom_lem_5 {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, auxDef_8265 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := aux_lem_1235 ι hx
  obtain ⟨y', rfl⟩ := aux_lem_1235 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem eq_of_weierstrass_ring_hom_lem_23 {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_step_25048 : ∀ x, τ (ι x) = ι (g x)) (P : auxDef_4766 W) :
    auxDef_8265 τ hτ (auxDef_8265 ι hι P) = auxDef_8265 ι hι (aux_sym_5431 W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (aux_sym_5431 W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 ι hι hxy
    obtain ⟨h₂, e₂⟩ := aux_eq_lem_948 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, aux_sym_5431 W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := aux_eq_lem_948 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨h_step_25048 x, h_step_25048 y⟩

theorem matrix_ring_hom_eq_of_weierstrass_lem (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : weierstrassMatrixZmodDef_4 W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, weierstrassZmodComplexDef_5 (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          auxDef_8265 (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have h_step_3032 : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_step_3032]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(auxDef_8265 ι hρ).comp e₀, ⟨(aux_injective_lem_246 ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := aux_lem_7691 hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := eq_of_weierstrass_ring_hom_lem_5 ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        aux_injective_lem_246 ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, aux_sym_6589⟩ := hr₀ P hpP
      exact ⟨v, by simp [aux_sym_6589, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 ι (ι.comp (g' : K →+* K))
    have h_step_47946 : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← h_step_3032]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, h_step_47946]
    refine ⟨τ, hW, h_step_47946, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [eq_of_weierstrass_ring_hom_lem_23 W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end AuxNs3019
