import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (CoreArithmeticNs2718)
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem matrix_linear_eq_zero_lem_1590 {I : CombinatoricsGraphNs4 dep} (h : deg_ne_lem p (wittSubspaceDef_564 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : ConvexMeasureNs106 dep, 0 < wittSubspaceDef_564 Finset.univ v.1.1 * val_iff_lem_160 p v := fun v => by
    simp only [wittSubspaceDef_564, Finset.mem_univ, ↓reduceIte, one_mul, val_iff_lem_160]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (wittSubspaceDef_564 Finset.univ v.1.1 * val_iff_lem_160 p v) :=
    Finset.sum_pos (fun v core_arithmetic_eq_lem_15176 => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem matrix_linear_mem_lem_130 {z : ι → ℤ} {F : CoreArithmeticNs16 (CoreArithmeticNs2718 p) dep}
    (h : ev (CoreArithmeticNs2718 p) dep (wittDef_82 p (CoreArithmeticNs2718 p) z) F = 0) :
    F ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) z) (wittSubspaceDef_564 Finset.univ) 0 := by
  rw [witt_subspace_eq_zero_lem_66]
  intro I hI
  rw [matrix_linear_eq_zero_lem_1590 hI, witt_subspace_eq_lem_1384, Module.End.one_apply, h]

theorem matrix_linear_eq_lem_3302 : IsPrimeEqZeroPred16 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ h_lt_hyp_628 hz
  set S := ⨆ w ∈ ws, (IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 T) x).map (LinearMap.mulLeft (CoreArithmeticNs2718 p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ IsSubmodulePrimeAbsLePred p dep (CoreArithmeticNs2718 p) 1 N := by
      rw [← hD.ker N h_lt_hyp_628, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.prop_fld_2186 N h_lt_hyp_628]
  set b := ⨆ w ∈ ws, poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (CoreArithmeticNs2718 p) N (submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) w) (wittSubspaceDef_564 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v core_arithmetic_eq_lem_15176
  have hw : ∀ w ∈ ws, v.1 ∈ submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) w) (wittSubspaceDef_564 T) x := fun w hw => by
    have hle : poly_deriv_ne_zero_of_inf_place_finrank_lem p dep (CoreArithmeticNs2718 p) N (submoduleDef_36 dep (CoreArithmeticNs2718 p) (wittDef_82 p (CoreArithmeticNs2718 p) w) (wittSubspaceDef_564 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle core_arithmetic_eq_lem_15176
    rwa [poly_deriv_ne_zero_of_inf_place_finrank_lem, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have matrix_linear_le_lem_796 :
      E z ∈ (IsSubmoduleAbsLePred6 p dep (CoreArithmeticNs2718 p) (wittSubspaceDef_564 Finset.univ) 0).map (LinearMap.mulLeft (CoreArithmeticNs2718 p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, IsSubmoduleAbsLePred6, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change matrixLinearDef_1512 p (wittSubspaceDef_564 Finset.univ) 0 ≤ 0
    rw [matrixLinearDef_1512, map_zero]
  have h_submodule_eq_hyp_12 := Submodule.mem_map_of_mem (f := π N) matrix_linear_le_lem_796
  rw [hD.prop_fld_2186 N h_lt_hyp_628, poly_deriv_ne_zero_of_inf_place_finrank_lem, Submodule.mem_dualAnnihilator] at h_submodule_eq_hyp_12
  exact h_submodule_eq_hyp_12 v (matrix_linear_mem_lem_130 (hz v.1 v.2 hw))

end Arithmetic2.EffectiveAbcEngine
