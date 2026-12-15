module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial TensorProduct MatrixLinearNs2248

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem mvpoly_poly_submodule_eq_lem_6 (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem matrix_linear_eq_of_mvpoly_poly_lem_124 {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [mvpoly_poly_submodule_eq_lem_6] using h

private def mvpolyPolyMvpolyDef_396 {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace MatrixLinearNs2248

variable (C : MatrixLinearNs2248 ι B)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_16 (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    mvpolyPolyMvpolyDef_396 (C.twist j) d u ∈ C.abs_exists_lem_108 j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [mvpolyPolyMvpolyDef_396]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem matrix_linear_eq_of_mvpoly_poly_lem_294 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (mvpolyPolyMvpolyDef_396 (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have h_step_hyp_11634 := Submodule.mem_pi.1 core_arithmetic_eq_lem_15176 k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at h_step_hyp_11634
    rw [← homogeneousComponent_eq_self h_step_hyp_11634]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [matrix_linear_eq_of_mvpoly_poly_lem_124 hh, mvpolyPolyMvpolyDef_396]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at h_step_hyp_11634
    rw [h_step_hyp_11634]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [mvpolyPolyMvpolyDef_396, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def submoduleMatrixDef_14 (h : PolynomialRingsStruct216.{u}) (j : ℕ) (d : ℤ) :
    C.abs_exists_lem_108 (j + 1) d →ₗ[B] C.abs_exists_lem_108 j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.abs_exists_lem_108 (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem mvpoly_poly_eq_lem_1486 (h : PolynomialRingsStruct216.{u}) (j : ℕ) (d : ℤ) (v : C.abs_exists_lem_108 (j + 1) d) :
    (C.submoduleMatrixDef_14 h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem matrix_linear_eq_lem_4470 (h : PolynomialRingsStruct216.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.IsMatrixLinearExistsPred138 j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.submoduleMatrixDef_14 h (j + 1) d) =
      LinearMap.ker (C.submoduleMatrixDef_14 h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [mvpoly_poly_eq_lem_1486, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : (C.diff j).mulVec v = 0 := congrArg Subtype.val core_arithmetic_eq_lem_15176
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 abs_sum_le_lem_246
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem matrix_eq_lem_2472 (h : PolynomialRingsStruct216.{u}) (d : ℤ) :
    LinearMap.range (C.submoduleMatrixDef_14 h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.abs_exists_lem_108 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.matrix_linear_mem_of_mvpoly_poly_lem_16 1 d w⟩, Subtype.ext (C.matrix_linear_eq_of_mvpoly_poly_lem_294 v.2 w hw)⟩

end MatrixLinearNs2248

theorem matrix_linear_eq_lem_10710 : IsPolynomialRingsEqPred1646.{u} := by
  intro h_supp_mem_hyp_54 hbc hmul core_arithmetic_exists_lem_630 ι B B' _ _ _ _ C d₀ k h_step_hyp_56470 matrix_linear_exists_of_mvpoly_poly_lem_80 j hj d hd v core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.abs_exists_lem_108 i d) := fun i =>
    have := (h_supp_mem_hyp_54 ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.submoduleMatrixDef_14 hmul (i + 1) d) =
      LinearMap.ker (C.submoduleMatrixDef_14 hmul i d) := fun i hi => C.matrix_linear_eq_lem_4470 hmul (h_step_hyp_56470 i hi) hd
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i < k, Module.Flat B (C.abs_exists_lem_108 i d ⧸ LinearMap.range (C.submoduleMatrixDef_14 hmul i d)) →
      Module.Flat B (C.abs_exists_lem_108 (i + 1) d ⧸ LinearMap.range (C.submoduleMatrixDef_14 hmul (i + 1) d)) ∧
        LinearMap.range ((C.submoduleMatrixDef_14 hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.submoduleMatrixDef_14 hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := core_arithmetic_exists_lem_630 B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have h_finrank_eq_hyp_14 : ∀ i ≤ k,
      Module.Flat B (C.abs_exists_lem_108 i d ⧸ LinearMap.range (C.submoduleMatrixDef_14 hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := matrix_linear_exists_of_mvpoly_poly_lem_80 d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.matrix_eq_lem_2472 hmul d))
    | succ i ih => exact (mvpoly_poly_ideal_exists_lem_42 i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.submoduleMatrixDef_14 hmul i d).baseChange B' =
      (C.injDef (algebraMap B B')).submoduleMatrixDef_14 hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, MatrixLinearNs2248.mvpoly_poly_eq_lem_1486, MatrixLinearNs2248.mvpoly_poly_eq_lem_1486, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, core_arithmetic_eq_lem_15176⟩ ∈ LinearMap.ker ((C.submoduleMatrixDef_14 hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, core_arithmetic_eq_lem_15176⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext abs_sum_le_lem_246
  rw [← (mvpoly_poly_ideal_exists_lem_42 j hj (h_finrank_eq_hyp_14 j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    MatrixLinearNs2248.mvpoly_poly_eq_lem_1486] at this
  exact this.symm

end Arithmetic2.AbelianHeights.MatrixLinearNs8
