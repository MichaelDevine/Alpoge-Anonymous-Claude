module
public import Proofs.MvPolynomial.MvpolyMatrixLinearMap

public section

noncomputable section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem of_mvpoly_lem_93 {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace AuxNs5437

variable {ι R : Type*} [CommRing R] (C : AuxNs5437 ι R)

private def mvpolyDef_304 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem mem_of_mvpoly_lem_69 (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.mvpolyDef_304 j d v ∈ C.aux_sym_2433 j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [mvpolyDef_304, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem eq_of_mvpoly_lem_168 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (aux_sym_6589 : v ∈ C.aux_sym_2433 j d) : C.mvpolyDef_304 j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 aux_sym_6589 l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [mvpolyDef_304, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [mvpolyDef_304, h, ↓reduceIte, hl]

private theorem matrix_eq_of_mvpoly_lem_3 (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.mvpolyDef_304 (j + 1) d u) = C.mvpolyDef_304 j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, mvpolyDef_304]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [of_mvpoly_lem_93 hh]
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

private theorem aux_sym_902 {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (aux_sym_6589 : v ∈ C.aux_sym_2433 (j + 1) d) : (C.diff j).mulVec v ∈ C.aux_sym_2433 j d := by
  rw [← C.eq_of_mvpoly_lem_168 aux_sym_6589, matrix_eq_of_mvpoly_lem_3]
  exact C.mem_of_mvpoly_lem_69 j d _

private def matrixLinearMapDef_23 (d : ℤ) : C.aux_sym_2433 1 d →ₗ[R] C.aux_sym_2433 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.aux_sym_2433 1 d).subtype)
    fun v => C.aux_sym_902 v.2

private abbrev matrixSubmoduleLinearMapDef (d : ℤ) : Submodule R (C.aux_sym_2433 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.aux_sym_2433 0 d).subtype

private theorem linear_map_lem_8 (d : ℤ) : LinearMap.range (C.matrixLinearMapDef_23 d) = C.matrixSubmoduleLinearMapDef d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.mvpolyDef_304 1 d u, C.mem_of_mvpoly_lem_69 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.mvpolyDef_304 1 d u) = x.1
    rw [matrix_eq_of_mvpoly_lem_3, show (C.diff 0).mulVec u = x.1 from hu, C.eq_of_mvpoly_lem_168 x.2]

end AuxNs5437

open AuxNs5437

theorem aux_lem_17200 : auxDef_13776.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.aux_sym_125 (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.matrixLinearMapDef_23 d).baseChange B' =
      C'.matrixLinearMapDef_23 d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.matrixLinearMapDef_23 d v) = C'.matrixLinearMapDef_23 d (e₁ (1 ⊗ₜ v)) := by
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
  have hc : ∀ s, e ((C.matrixLinearMapDef_23 d).baseChange B' s) = C'.matrixLinearMapDef_23 d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.matrixLinearMapDef_23 d).baseChange B')
      ((C.matrixSubmoduleLinearMapDef d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, linear_map_lem_8]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.matrixSubmoduleLinearMapDef d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.matrixSubmoduleLinearMapDef d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have aux_sym_5181 : LinearMap.ker ψ = C'.matrixSubmoduleLinearMapDef d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.linear_map_lem_8 d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ aux_sym_5181.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end aux_sym_5167.aux_sym_6953.AuxNs41
