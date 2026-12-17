module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33
public import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField15
public import Proofs.Polynomial.PolyRingHomAlgHomMem3
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem eq_of_weierstrass_ring_hom_lem_8 {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, auxDef_8265 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := aux_lem_1235 ι hx
  obtain ⟨y', rfl⟩ := aux_lem_1235 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem eq_of_weierstrass_ring_hom_lem_11 {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_step_25048 : ∀ x, τ (ι x) = ι (g x)) (P : auxDef_4766 W₁) :
    auxDef_8265 τ hτ (auxDef_8265 ι hι P) = auxDef_8265 ι hι (aux_sym_5431 W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (aux_sym_5431 W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := aux_eq_lem_948 ι hι hxy
    obtain ⟨h₂, e₂⟩ := aux_eq_lem_948 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, aux_sym_5431 W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := aux_eq_lem_948 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨h_step_25048 x, h_step_25048 y⟩

theorem eq_of_ring_hom_complex_lem_40 (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      auxDef_8265 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : auxDef_4766 (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, aux_sym_5431 (W.map f) g T ∈ AddSubgroup.zmultiples T := by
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
  obtain ⟨T, hT⟩ : ∃ T, auxDef_8265 ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := aux_lem_7691 aux_lem_12242 aux_sym_6140
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact eq_of_weierstrass_ring_hom_lem_8 ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (aux_injective_lem_246 ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := ring_hom_eq_lem_17 ι (ι.comp (g : L →+* L))
  have h_step_29652 : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← h_step_17158]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact h_step_29652 (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW h_step_29652)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, aux_injective_lem_246 ι hρ ?_⟩
  rw [map_zsmul, hk, eq_of_weierstrass_ring_hom_lem_11 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem le_of_finrank_ring_hom_lem_3 {B : ℕ → ℕ} (hB : weierstrassNumberFieldFinrankDef_71 B) (hΔ : W.Δ ≠ 0) (aux_sym_7610 : weierstrassRingHomComplexDef_3 W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      auxDef_8265 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := eq_of_ring_hom_complex_lem_40 hΔ σ f κ hf P hP hstab
  have h_step_47578 : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have h_step_1749 : weierstrassRingHomComplexDef_3 (W.map f) := fun σ' L hL α hα =>
    aux_sym_7610 (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m h_step_47578 h_step_1749 hm hTs

end AuxNs3019.AuxNs273
