module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem matrix_linear_eq_of_mvpoly_poly_lem_124 {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace MatrixLinearNs2248

variable {ι R : Type*} [CommRing R] (C : MatrixLinearNs2248 ι R)

private def mvpolyPolyMvpolyDef_396 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem matrix_linear_mem_of_mvpoly_poly_lem_140 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.mvpolyPolyMvpolyDef_396 j d v ∈ C.abs_exists_lem_108 j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [mvpolyPolyMvpolyDef_396, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_324 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 j d) : C.mvpolyPolyMvpolyDef_396 j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 core_arithmetic_eq_lem_15176 l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [mvpolyPolyMvpolyDef_396, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [mvpolyPolyMvpolyDef_396, h, ↓reduceIte, hl]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_294 (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.mvpolyPolyMvpolyDef_396 (j + 1) d u) = C.mvpolyPolyMvpolyDef_396 j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, mvpolyPolyMvpolyDef_396]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [matrix_linear_eq_of_mvpoly_poly_lem_124 hh]
    by_cases hl : 0 ≤ d - C.twist (j + 1) l
    · simp only [hl, ↓reduceIte, show n ≤ (d - C.twist j k).toNat by omega,
        show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · simp only [hl, ↓reduceIte, show ¬n ≤ (d - C.twist j k).toNat by omega, mul_zero]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

private theorem matrix_linear_mem_of_mvpoly_poly_lem_8 {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 (j + 1) d) : (C.diff j).mulVec v ∈ C.abs_exists_lem_108 j d := by
  rw [← C.matrix_linear_eq_of_mvpoly_poly_lem_324 core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_294]
  exact C.matrix_linear_mem_of_mvpoly_poly_lem_140 j d _

private def submoduleMatrixDef_14 (d : ℤ) : C.abs_exists_lem_108 1 d →ₗ[R] C.abs_exists_lem_108 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.abs_exists_lem_108 1 d).subtype)
    fun v => C.matrix_linear_mem_of_mvpoly_poly_lem_8 v.2

private abbrev submoduleMatrixDef_12 (d : ℤ) : Submodule R (C.abs_exists_lem_108 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.abs_exists_lem_108 0 d).subtype

private theorem matrix_linear_eq_lem_4470 (d : ℤ) : LinearMap.range (C.submoduleMatrixDef_14 d) = C.submoduleMatrixDef_12 d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.mvpolyPolyMvpolyDef_396 1 d u, C.matrix_linear_mem_of_mvpoly_poly_lem_140 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.mvpolyPolyMvpolyDef_396 1 d u) = x.1
    rw [matrix_linear_eq_of_mvpoly_poly_lem_294, show (C.diff 0).mulVec u = x.1 from hu, C.matrix_linear_eq_of_mvpoly_poly_lem_324 x.2]

end MatrixLinearNs2248

open MatrixLinearNs2248

theorem matrix_linear_eq_lem_7332 : IsPolynomialRingsEqPred1634.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.injDef (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.submoduleMatrixDef_14 d).baseChange B' =
      C'.submoduleMatrixDef_14 d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.submoduleMatrixDef_14 d v) = C'.submoduleMatrixDef_14 d (e₁ (1 ⊗ₜ v)) := by
      refine Subtype.ext (funext fun k => (he _ k).trans ?_)
      change MvPolynomial.map (algebraMap B B') ((C.diff 0).mulVec v.1 k) =
        ((C.diff 0).map (MvPolynomial.map (algebraMap B B'))).mulVec (e₁ (1 ⊗ₜ v)).1 k
      exact (RingHom.map_mulVec (MvPolynomial.map (algebraMap B B')) (C.diff 0) v.1 k).trans
        (congrArg (fun w => Matrix.mulVec _ w k) (funext fun l => (he₁ v l).symm))
    have ha : ∀ {M : Type u} [AddCommGroup M] [Module B M] (m : M),
        a ⊗ₜ[B] m = a • (1 ⊗ₜ[B] m : B' ⊗[B] M) := fun m => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [ha, ha, map_smul, map_smul, map_smul, h1]
  have hc : ∀ s, e ((C.submoduleMatrixDef_14 d).baseChange B' s) = C'.submoduleMatrixDef_14 d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.submoduleMatrixDef_14 d).baseChange B')
      ((C.submoduleMatrixDef_12 d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, matrix_linear_eq_lem_4470]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.submoduleMatrixDef_12 d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.submoduleMatrixDef_12 d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have det_exists_lem_30 : LinearMap.ker ψ = C'.submoduleMatrixDef_12 d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.matrix_linear_eq_lem_4470 d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ det_exists_lem_30.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs8
