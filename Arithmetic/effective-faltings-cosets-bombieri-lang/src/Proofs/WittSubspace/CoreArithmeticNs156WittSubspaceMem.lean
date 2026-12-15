module
public import Proofs.WittSubspace.CoreArithmeticNs156WittSubspaceNs616Part2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs616

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem witt_subspace_mem_of_witt_lem_22 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (h : P ∈ wittSubmoduleWittDef p K m θ e g) (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    D p K I P ∈ wittSubmoduleWittDef p K m θ e (g - (e + m + 1) * deg_ne_lem p 1 I) := by
  simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, sum_mem_lem_2046, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have IsPolyCoeffNatDegLePred6 : deg_ne_lem p 1 L = deg_ne_lem p 1 J + deg_ne_lem p 1 I := by
    have h_step_hyp_57022 : absDef_436 p L = absDef_436 p J + absDef_436 p I := by simpa using hL
    simp only [sum_eq_lem_1924, h_step_hyp_57022, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [IsPolyCoeffNatDegLePred6]; ring

end WittSubspaceNs616

open WittSubspaceNs616 in
theorem witt_subspace_le_lem_1304 : WittSubspaceNs616 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ deg_ne_lem p 1 I := witt_subspace_le_lem_98 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [IsWittSubmoduleWittLePred2, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, core_arithmetic_eq_lem_15176⟩ := hP
  refine ⟨?_, fun v e he matrix_linear_eq_lem_4016 => ?_⟩
  · have h := witt_subspace_mem_lem_516 I hd
    rw [supp_iff_lem_50] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := witt_subspace_mem_of_witt_lem_22 (core_arithmetic_eq_lem_15176 v e he matrix_linear_eq_lem_4016) I
    simp only [wittSubmoduleWittDef, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have matrix_eq_zero_lem_168 := h J
    rw [IsSubmoduleAbsLePred14, mem_restrictSupport_iff] at matrix_eq_zero_lem_168 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ matrix_eq_zero_lem_168 ha)
    have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * deg_ne_lem p 1 I ≤ 2 * (m + 1) * e * deg_ne_lem p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * deg_ne_lem p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156
