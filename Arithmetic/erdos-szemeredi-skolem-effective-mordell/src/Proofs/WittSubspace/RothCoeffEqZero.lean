module
public import Proofs.PolynomialRings.RothMvpolyPolySqrt
public import Proofs.WittSubspace.WittSubspaceNs738WittEq70

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_zero_of_mvpoly_poly_lem_72 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (wittDef_82 p K z) ((aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : CoreArithmeticNs16 K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (wittDef_82 p K z)).toRingHom with hφ
  set T : WittVector p (CoreArithmeticNs16 K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (threeSiteGhzOrWittVar p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (wittDef_82 p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, threeSiteGhzOrWittVar,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) K) ρ) = 0 := by
    rw [WittSubspaceNs738.polynomial_rings_eq_of_mvpoly_poly_lem_142, funext huni, ← WittSubspaceNs738.polynomial_rings_eq_of_mvpoly_poly_lem_142, WittSubspaceNs738.witt_eq_of_mvpoly_poly_lem, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem witt_subspace_eq_zero_lem_204 {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : ConvexMeasureNs106 dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : CoreArithmeticNs16 K dep) (hQ : Q ∈ IsSubmoduleAbsLePred4 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : CombinatoricsGraphNs4 dep) ∈ (Q.support : Set (CombinatoricsGraphNs4 dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, deg_ne_lem, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem witt_subspace_eq_lem_534 : IsMvpolyPolyPrimeEqZeroPred := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct234 R => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) with hφ
  have h0 : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact witt_subspace_eq_zero_lem_204 φ _
      (fun v => coeff_eq_zero_of_mvpoly_poly_lem_72 z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F) *
      IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end Arithmetic2.Roth
