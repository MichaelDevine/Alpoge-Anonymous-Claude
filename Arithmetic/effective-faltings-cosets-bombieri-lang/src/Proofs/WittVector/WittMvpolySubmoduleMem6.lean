module
public import Proofs.WittVector.WittMvpolyPrime19

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.AuxNs306
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3669

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem mem_of_witt_lem_14 {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : AuxStruct4 K (auxDef_2553 2 (m + 1))}
    (h : P ∈ wittSubmoduleComapDef p K m θ e g) (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    D p K I P ∈ wittSubmoduleComapDef p K m θ e (g - (e + m + 1) * aux_sym_377 p 1 I) := by
  simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, coeff_sum_mem_lem_7, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have aux_sym_8921 : aux_sym_377 p 1 L = aux_sym_377 p 1 J + aux_sym_377 p 1 I := by
    have h_step_50472 : aux_sym_8248 p L = aux_sym_8248 p J + aux_sym_8248 p I := by simpa using hL
    simp only [sum_eq_lem_677, h_step_50472, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [submoduleDef_121, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [aux_sym_8921]; ring

end AuxNs3669

open AuxNs3669 in
theorem aux_lem_32269 : AuxNs3669 := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ aux_sym_377 p 1 I := aux_le_lem_931 (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [wittSubmoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, aux_sym_6589⟩ := hP
  refine ⟨?_, fun v e he aux_sym_3326 => ?_⟩
  · have h := aux_mem_lem_2196 I hd
    rw [aux_sym_6919] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := mem_of_witt_lem_14 (aux_sym_6589 v e he aux_sym_3326) I
    simp only [wittSubmoduleComapDef, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have aux_sym_5952 := h J
    rw [submoduleDef_121, mem_restrictSupport_iff] at aux_sym_5952 ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ aux_sym_5952 ha)
    have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * aux_sym_377 p 1 I ≤ 2 * (m + 1) * e * aux_sym_377 p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * aux_sym_377 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end aux_sym_5167.AuxNs477.AuxNs306
