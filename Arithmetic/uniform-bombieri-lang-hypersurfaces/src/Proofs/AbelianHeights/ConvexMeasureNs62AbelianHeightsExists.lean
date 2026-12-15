module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart4
public import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
public import Proofs.CoreArithmetic.CorollariesArtinGaloisMem
public import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {W : WeierstrassCurve F}

private theorem abelian_heights_exists_lem_54 {L : Type} [Field L] [IsAlgClosed L] (ι : L →+* ℂ)
    {W₀ : WeierstrassCurve L} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, IsAbelianHeightsExistsPred162 ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := artin_galois_mem_of_ideal_lem_2 ι hx
  obtain ⟨y', rfl⟩ := artin_galois_mem_of_ideal_lem_2 ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

private theorem abelian_heights_eq_lem_1270 {E : Type} [Field E] (W₁ : WeierstrassCurve E)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure E →+* ℂ)
    (hι : (W₁.baseChange (AlgebraicClosure E)).map ι = W')
    (g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (h_step_hyp_28338 : ∀ x, τ (ι x) = ι (g x)) (P : SchemesCurvesStruct92 W₁) :
    IsAbelianHeightsExistsPred162 τ hτ (IsAbelianHeightsExistsPred162 ι hι P) = IsAbelianHeightsExistsPred162 ι hι (schemesCurvesDef_452 W₁ g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (schemesCurvesDef_452 W₁ g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := abelian_heights_eq_lem_148 ι hι hxy
    obtain ⟨h₂, e₂⟩ := abelian_heights_eq_lem_148 τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, schemesCurvesDef_452 W₁ g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := abelian_heights_eq_lem_148 ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨h_step_hyp_28338 x, h_step_hyp_28338 y⟩

theorem abelian_heights_mem_lem_62 (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ)
    (hf : κ.comp f = σ) (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    ∃ T : SchemesCurvesStruct92 (W.map f), addOrderOf T = addOrderOf P ∧
      ∀ g, schemesCurvesDef_452 (W.map f) g T ∈ AddSubgroup.zmultiples T := by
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
  obtain ⟨T, hT⟩ : ∃ T, IsAbelianHeightsExistsPred162 ι hρ T = P := by
    rcases P with _ | ⟨x, y, hxy⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := polynomial_rings_prop_lem_482 zeta_lseries_eq_lem_36 deriv_eq_lem_500
        W σ hΔ hP hxy (addOrderOf_nsmul_eq_zero _)
      exact abelian_heights_exists_lem_54 ι hρ hxy hx hy
  subst hT
  refine ⟨T, addOrderOf_injective _ (inj_eq_lem_336 ι hρ) T |>.symm, fun g => ?_⟩
  obtain ⟨τ, hτ⟩ := polynomial_rings_eq_lem_702 ι (ι.comp (g : L →+* L))
  have h_step_hyp_33666 : ∀ x, τ (κ x) = κ x := fun x => by
    rw [← h_step_hyp_19388]
    simp only [RingHom.comp_apply, hτ]
    exact congrArg ι (g.commutes x)
  have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
    rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
    congr 1
    ext x
    exact h_step_hyp_33666 (f x)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hstab τ hW h_step_hyp_33666)
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, inj_eq_lem_336 ι hρ ?_⟩
  rw [map_zsmul, hk, abelian_heights_eq_lem_1270 (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW
    (fun x => hτ x)]

theorem abelian_heights_le_of_finrank_lem {B : ℕ → ℕ} (hB : FinrankStruct136 B) (hΔ : W.Δ ≠ 0) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W)
    (σ : F →+* ℂ) (f : F →+* K) (κ : K →+* ℂ) (hf : κ.comp f = σ) {m : ℕ} (hm : finrank ℚ K ≤ m)
    (P : (W.map σ).toAffine.Point) (hP : 0 < addOrderOf P)
    (hstab : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ), (∀ x, τ (κ x) = κ x) →
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h P ∈ AddSubgroup.zmultiples P) :
    addOrderOf P ≤ B m := by
  obtain ⟨T, hT, hTs⟩ := abelian_heights_mem_lem_62 hΔ σ f κ hf P hP hstab
  have h_ne_zero_hyp_1772 : (W.map f).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero f).2 hΔ
  have h_step_hyp_2026 : IsAbelianHeightsExistsPred52 (W.map f) := fun σ' L hL α hα =>
    abs_eq_lem_1044 (σ'.comp f) L (by rwa [WeierstrassCurve.map_map] at hL) α hα
  exact hT ▸ hB K (W.map f) T m h_ne_zero_hyp_1772 h_step_hyp_2026 hm hTs

end Corollaries.ConvexMeasureNs62
