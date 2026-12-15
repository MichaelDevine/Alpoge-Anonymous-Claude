import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)

private lemma witt_subspace_eq_lem_1394 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (core_arithmetic_eq_lem_17526 : (k : ℝ) < t) :
    IsConvexMeasureLePred100 p K n t k r = ⊥ := by
  have h : (IsSubmoduleAbsLePred4 p (fun _ : κ => n) K 1 t ⊓ IsSubmoduleAbsLePred p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [IsSubmoduleAbsLePred4, mem_restrictSupport_iff] at h₁
    rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ deg_ne_lem p 1 a := h₁ ha
    have e₂ : deg_ne_lem p 1 a ≤ k := h₂ ha
    linarith
  rw [IsConvexMeasureLePred100, h, Submodule.map_bot]

private lemma coeff_eq_of_witt_mvpoly_lem_30 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) P).coeff 0) =
      (wittMvpolyPolyDef_6 p K x P).coeff 0 := by
  let f : MatrixLinearNs166 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (wittMvpolyPolyDef_6 p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, threeSiteGhzOrWittVar, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem witt_subspace_eq_lem_2452 : IsWittMvpolyPolyEqZeroPred4 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x core_arithmetic_eq_lem_17526 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [witt_subspace_eq_lem_1394 p (m + 1) _ (by exact_mod_cast core_arithmetic_eq_lem_17526), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have matrix_eq_zero_lem_168 : (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : σ ⊕ ν => m + 1) K) (matrixDetDerivDef ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := coeff_eq_of_witt_mvpoly_lem_30 p m x (matrixDetDerivDef ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ matrix_eq_zero_lem_168)

end Arithmetic2.FixedDegree
