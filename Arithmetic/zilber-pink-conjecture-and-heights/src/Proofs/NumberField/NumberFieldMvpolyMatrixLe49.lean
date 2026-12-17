import Proofs.NumberField.NumberFieldMvpolyMatrix124

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_1601
open Matrix MvPolynomial Filter Topology aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832 (AuxNs6773)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
variable (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) {k : AuxStruct297} [NumberField k]
theorem le_of_number_field_lem_77 (k : AuxStruct297) [NumberField k] : 0 ≤ finrankLogDef_3 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem finrank_complex_eq_lem_14 {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : complexDef_631 (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem aux_sym_2116 {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ complexDef_631 fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, finrank_complex_eq_lem_14 h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem aux_lem_484 (aux_sym_2616 : aux_sym_2859.aux_sym_10335) {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} (h : C.AuxStruct101 k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (aux_sym_5940 : 0 ≤ η) (b : complexDef_631 (aux_sym_138 (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.AuxNs211 k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, aux_sym_138 (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have aux_sym_6643 : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := aux_sym_2616 k _ w aux_sym_6643
  rw [hw, finrank_complex_eq_lem_14 h0 aux_sym_6643] at b
  refine ⟨aux_sym_5940, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end aux_sym_6671.Z.aux_sym_1601
