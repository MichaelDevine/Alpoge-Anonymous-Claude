module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField19
public import Proofs.MvPolynomial.MvpolyPolyMatrix126

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace AuxNs3512.aux_sym_10280
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem aux_lem_28390 (X Y : matrixZmodDef_42 p) : matrixTraceZmodDef_2 X Y = (X + Y).det - X.det - Y.det := by
  simp only [matrixTraceZmodDef_2, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem aux_eq_lem_80 (X Y : matrixZmodDef_42 p) : matrixTraceZmodDef_2 X Y = matrixTraceZmodDef_2 Y X := by
  rw [aux_lem_28390, aux_lem_28390, add_comm]; ring

theorem aux_eq_lem_74 (X X' Y : matrixZmodDef_42 p) : matrixTraceZmodDef_2 (X + X') Y = matrixTraceZmodDef_2 X Y + matrixTraceZmodDef_2 X' Y := by
  simp [matrixTraceZmodDef_2, add_mul]

theorem aux_iff_lem_1063 (U : Sub p) (X : matrixZmodDef_42 p) : AuxNs2332 U (-X) ↔ AuxNs2332 U X := by
  simp [AuxNs2332, matrixTraceZmodDef_2]

theorem sum_lem_140 (U : Sub p) (Y : matrixZmodDef_42 p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0) =
      if AuxNs2332 U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [aux_eq_lem_80, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [AuxNs2332, not_forall] at h
    obtain ⟨Z, aux_sym_5944, aux_sym_8036⟩ := h
    have h1 : ZMod.stdAddChar (-matrixTraceZmodDef_2 Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact aux_sym_8036 (by rw [aux_eq_lem_80]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right aux_sym_5944, aux_eq_lem_74, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def aux_sym_283 (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem complex_eq_lem_90 (t : ℝ) (ht : 0 < t) : (aux_sym_283 t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [aux_sym_283, mul_pow]

omit [Fact p.Prime] in
theorem complex_exp_eq_lem_40 (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (aux_sym_283 t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [aux_sym_283, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem aux_eq_lem_6964 (t : ℝ) (ht : 0 < t) : ModularGroup.S • aux_sym_283 t ht = aux_sym_283 t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [aux_sym_283, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def aux_sym_4203 (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def aux_sym_9191 (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem aux_sym_282 {G : matrixZmodDef_42 p → ℍ → ℂ} {g : ℕ → matrixZmodDef_42 p → ℂ} (hG : AuxNs3277 G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (aux_sym_4203 y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (aux_sym_9191 p i y m : ℂ) * ∑ X, if AuxNs2332 U X then g m X else 0) (-s) := by
  obtain ⟨aux_sym_4200, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : matrixZmodDef_42 p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (aux_sym_283 t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (aux_sym_4200 X).2 (aux_sym_283 t ht)
      simp only [pow_zero, one_mul, complex_exp_eq_lem_40] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold aux_sym_4203
    congr 1
    field_simp, ?_⟩
  have h := (key (AuxNs2332 U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold aux_sym_9191
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (aux_sym_283 _ (inv_pos.2 ht)) else 0) = (aux_sym_283 _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0) * G Y (aux_sym_283 _ ht)) := fun X => by
      rw [← aux_eq_lem_6964 _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_lem_140, hU]
    simp only [complex_eq_lem_90, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : matrixZmodDef_42 p, if AuxNs2332 U X then G X (aux_sym_283 _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end AuxNs3512.aux_sym_10280
