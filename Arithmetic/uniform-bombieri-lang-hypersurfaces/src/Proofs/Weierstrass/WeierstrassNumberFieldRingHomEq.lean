module
public import Proofs.Weierstrass.WeierstrassMatrixZmod3
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3
public import Proofs.Weierstrass.WeierstrassRingHom

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem of_weierstrass_number_field_lem_4 (hU : weierstrassComplexDef_31) (hF : weierstrassComplexDef_18) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : weierstrassZmodComplexDef_5 (W.map σ) p e)
    (h_step_50883 : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, auxDef_8265 (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    weierstrassZmodDef_2 (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have h_step_17158 : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, h_step_17158, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, auxDef_8265 ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := aux_lem_7691 hU hF W σ hΔ hp.pos hxy hT
      exact eq_of_weierstrass_ring_hom_lem_5 ι hρ hxy hx hy
  have h_step_40064 : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (h_step_40064 v)
  let e₀ : (Fin 2 → ZMod p) →+ auxDef_4766 (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      aux_injective_lem_246 ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, auxDef_8265 ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, aux_sym_6589⟩ := he.2 (auxDef_8265 ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, aux_injective_lem_246 ι hρ (by rw [he₀, aux_sym_6589])⟩
  · obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 ι (ι.comp (g : L →+* L))
    have h_step_29652 : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← h_step_17158]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact h_step_29652 (f x)
    obtain ⟨c, hc⟩ := h_step_50883 τ hW h_step_29652
    refine ⟨c, fun v => aux_injective_lem_246 ι hρ ?_⟩
    rw [← eq_of_weierstrass_ring_hom_lem_23 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end AuxNs3019
