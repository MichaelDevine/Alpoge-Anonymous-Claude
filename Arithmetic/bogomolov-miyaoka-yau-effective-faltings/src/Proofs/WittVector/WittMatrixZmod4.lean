import Proofs.WittVector.WittZmodPrime2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs4893

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixDef_178 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem zmod_sum_eq_lem (Z X : aux_sym_1797 → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    zmodDef_166 Z X z = fun α ω => ∑ β, ((matrixDef_178 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * zmodDef_166 Z X 0 β ω := by
  funext α ω
  cases α <;> simp [zmodDef_166, matrixDef_178]
  ring

omit [Fact p.Prime] in
theorem aux_lem_24697 {Z X : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 fun ω b => zmodDef_166 Z X 0 b ω) (z : ZMod (p ^ n)) :
    AuxNs2909 fun ω b => zmodDef_166 Z X z b ω :=
  h.aux_lem_15845 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, zmodDef_166, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem of_matrix_coeff_lem {w : Matrix Unit Bool (AuxNs265 p)} (h : (w () false).coeff 0 ≠ 0) : AuxNs564 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem aux_lem_6330 (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) :=
  of_matrix_coeff_lem (by simp [matrixDef_132])

omit [NeZero p] in
theorem aux_eq_lem_2424 (r : ℤ) (s : AuxNs265 p) :
    matrixDef_132 s * (matrixDef_178 r).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_132 ((r : AuxNs265 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixDef_132, matrixDef_178]
  ring

end AuxNs4893

open AuxNs4893 in
theorem aux_lem_19331 : AuxNs4893 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_step_28804 := aux_lem_24697 hU z
  have pull : ∀ s, ξ (zmodDef_166 Z X z) (matrixDef_132 s) a = ξ (zmodDef_166 Z X 0) (matrixDef_132 ((z.val : AuxNs265 p) + s)) a := by
    intro s
    have e := hF.pull (zmodDef_166 Z X 0) (matrixDef_178 (z.val : ℤ)) (matrixDef_132 s) a hU
      (by rw [zmod_sum_eq_lem Z X z] at h_step_28804; exact h_step_28804) (aux_lem_6330 s)
    rw [← zmod_sum_eq_lem, aux_eq_lem_2424] at e
    simpa using e
  have hframe : AuxNs564 (aux_sym_4969 false t (matrixDef_132 (y - (z.val : AuxNs265 p)))) :=
    of_matrix_coeff_lem (by simp [aux_sym_4969, matrixDef_132])
  have e1 : ξ (zmodDef_166 Z X 0) (matrixDef_132 y) a = ξ (zmodDef_166 Z X z) (matrixDef_132 (y - (z.val : AuxNs265 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (zmodDef_166 Z X 0) (matrixDef_132 ((z.val : AuxNs265 p) + WittVector.teichmuller p ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p) *
      (y - (z.val : AuxNs265 p)))) a = ξ (zmodDef_166 Z X z) (aux_sym_4969 false t (matrixDef_132 (y - (z.val : AuxNs265 p)))) a := by
    rw [← pull, ← hF.unit (zmodDef_166 Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (aux_sym_7932 p)ˣ) : aux_sym_7932 p)) h_step_28804 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [aux_sym_4969, matrixDef_132, ← mul_assoc, ← map_mul]
    · simp [aux_sym_4969, matrixDef_132]
  have h := (hL z).2 _ a t (aux_lem_6330 (y - (z.val : AuxNs265 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end aux_sym_5167.aux_sym_10058.AuxNs4129
