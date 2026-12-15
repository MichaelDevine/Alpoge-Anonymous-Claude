import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq
import Proofs.MatrixLinear.AbelianHeightsNs468MatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsNs468AbsLt554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

def matrixLinearDef_1186 (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem matrix_linear_mem_lem_2420 (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with h_step_hyp_43226
  have h_mem_hyp_3954 : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, core_arithmetic_eq_lem_15176, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp core_arithmetic_eq_lem_15176
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set IsDetMemPred2 := matrixLinearDef_1186 L N hN
  have h_finrank_le_hyp_28 : L.lattice ≤ S := le_sup_left
  have h_le_hyp_12208 : S ≤ IsDetMemPred2.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [IsDetMemPred2, matrixLinearDef_1186]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [IsDetMemPred2, matrixLinearDef_1186]
      field_simp
      linear_combination h
  let matrix_det_ne_zero_of_lin_indep_lem_4 := Submodule.basisOfPidOfLE h_le_hyp_12208 IsDetMemPred2.latticeBasis
  have artin_galois_exists_lem_314 : Module.finrank ℤ S = matrix_det_ne_zero_of_lin_indep_lem_4.1 := by
    rw [Module.finrank_eq_card_basis matrix_det_ne_zero_of_lin_indep_lem_4.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis matrix_det_ne_zero_of_lin_indep_lem_4.2
  have h_sum_hyp_116 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono h_le_hyp_12208
    rwa [PeriodPair.finrank_lattice] at this
  have h_finrank_le_hyp_112 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono h_finrank_le_hyp_28
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : matrix_det_ne_zero_of_lin_indep_lem_4.1 = 2 := by omega
  let polynomial_rings_eq_lem_4406 : Module.Basis (Fin 2) ℤ S := matrix_det_ne_zero_of_lin_indep_lem_4.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((polynomial_rings_eq_lem_4406.repr s 0 : ℤ) : ℂ) * (polynomial_rings_eq_lem_4406 0 : ℂ) + ((polynomial_rings_eq_lem_4406.repr s 1 : ℤ) : ℂ) * (polynomial_rings_eq_lem_4406 1 : ℂ) := by
    intro s
    have e := polynomial_rings_eq_lem_4406.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have h_mem_hyp_2074 : ⊤ ≤ Submodule.span ℝ (Set.range ![(polynomial_rings_eq_lem_4406 0 : ℂ), (polynomial_rings_eq_lem_4406 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(polynomial_rings_eq_lem_4406 0 : ℂ), (polynomial_rings_eq_lem_4406 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (h_finrank_le_hyp_28 L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (h_finrank_le_hyp_28 L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(polynomial_rings_eq_lem_4406 0 : ℂ), (polynomial_rings_eq_lem_4406 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_mem_hyp_2074 (by simp)
  refine ⟨⟨(polynomial_rings_eq_lem_4406 0 : ℂ), (polynomial_rings_eq_lem_4406 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← h_mem_hyp_3954]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (polynomial_rings_eq_lem_4406 0).2) (S.smul_mem n (polynomial_rings_eq_lem_4406 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨polynomial_rings_eq_lem_4406.repr ⟨z, hz⟩ 0, polynomial_rings_eq_lem_4406.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem matrix_linear_eq_lem_7540 (l : ℂ) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (T : (CoreArithmeticNs2748 l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : AbelianHeightsNs22 l, Λ.N = N ∧ Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, h_step_hyp_48176, h_step_hyp_26312⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L1 h_step_hyp_26312
  obtain ⟨z0, h_step_hyp_21172⟩ := hsurj T
  have h_step_hyp_14284 : ∀ k : ℤ, abelianHeightsDef_532 L1 (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L1 matrix_linear_le_lem_250) k z0
    rw [zsmul_eq_mul] at this
    rw [← h_step_hyp_21172]
    exact this
  have h_step_hyp_48894 : ∀ k : ℕ, abelianHeightsDef_532 L1 (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := h_step_hyp_14284 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have h_step_hyp_62912 : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← det_exists_lem_30, h_step_hyp_48894, ← hT, addOrderOf_nsmul_eq_zero]
  have h_step_hyp_30152 : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk h_step_hyp_56120
    rw [← det_exists_lem_30, h_step_hyp_48894] at h_step_hyp_56120
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero h_step_hyp_56120)
  obtain ⟨L', hL'⟩ := matrix_linear_mem_lem_2420 L1 z0 N (by omega) h_step_hyp_62912
  obtain ⟨L2, h_step_hyp_59340, h_step_hyp_24976⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_3990 L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [h_step_hyp_59340]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have h_step_hyp_6472 : abelianHeightsDef_624 L1 L2 (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) = AddSubgroup.zmultiples T := by
    rw [AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelian_heights_eq_lem_128 l L1 L2 matrix_linear_le_lem_250]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = abelianHeightsDef_532 L1 (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z
      rw [e1, matrix_linear_le_lem_250, (det_exists_lem_30 _).2 hk, zero_add, h_step_hyp_14284]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, h_step_hyp_14284 k⟩
  obtain ⟨_, _, h_step_hyp_14414, h_step_hyp_34578, h_step_hyp_29654⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2314
  have diff_det_eq_of_matrix_lem_6 : M.det.natAbs = N := by
    rw [← h_step_hyp_34578 l L1 L2 M h_step_hyp_26312 h0 h1, h_step_hyp_6472, nat_deg_exists_lem, Nat.card_zmultiples, hT]
  have hprim := h_step_hyp_29654 L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk h_step_hyp_56120 => diff_det_eq_of_matrix_lem_6 ▸ h_step_hyp_30152 k hk h_step_hyp_56120⟩
  refine ⟨⟨L1, L2, M, h_step_hyp_48176, h_step_hyp_24976, h0, h1, hprim, h_step_hyp_26312⟩, diff_det_eq_of_matrix_lem_6, ?_⟩
  show polyDef_8 (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (polynomial_rings_le_lem_2 l) = _
  rw [if_neg (by decide), h_step_hyp_14414 l L1 L2 h_step_hyp_26312 hle, h_step_hyp_6472]

end

end AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2
