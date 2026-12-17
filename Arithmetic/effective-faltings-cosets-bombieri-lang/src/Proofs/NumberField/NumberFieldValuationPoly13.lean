module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Proofs.NumberField.NumberFieldIdealExpLe

@[expose] public section

namespace AuxNs3019

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157

theorem aux_lem_26078 : auxDef_588 := by
  classical
  intro d A hA F _ _ hd S a b u v ha hb hu aux_sym_6589 huv
  set w := a * u with hw
  have hw0 : w ≠ 0 := mul_ne_zero ha hu.1
  have hw1 : w - 1 = -(b * v) := by rw [hw]; linear_combination huv
  have h_step_6783 : w ≠ 1 := by
    intro h
    have : -(b * v) = 0 := by rw [← hw1, h, sub_self]
    exact mul_ne_zero hb aux_sym_6589.1 (neg_eq_zero.mp this)
  have aux_sym_9398 {x : F} (hx : x ≠ 0) {p : HeightOneSpectrum (𝓞 F)} (hp : p ∉ finsetDef_122 x) :
      p.valuation F x = 1 := by
    by_contra h
    exact hp ((aux_iff_lem_416 hx).mpr h)
  set T := S ∪ finsetDef_122 a ∪ finsetDef_122 b
  have hT : ∀ p ∉ T, p.valuation F w = 1 ∧ p.valuation F (w - 1) = 1 := by
    intro p hp
    simp only [T, Finset.mem_union, not_or] at hp
    obtain ⟨⟨hpS, hpa⟩, hpb⟩ := hp
    refine ⟨?_, ?_⟩
    · rw [hw, map_mul, aux_sym_9398 ha hpa, hu.2 p hpS, one_mul]
    · rw [hw1, Valuation.map_neg, map_mul, aux_sym_9398 hb hpb, aux_sym_6589.2 p hpS, one_mul]
  have h_step_13447 : finrankIdealLogDef_6 w ≤ aux_decl_841 S + 2 * ht a + 2 * ht b := by
    calc finrankIdealLogDef_6 w ≤ aux_decl_841 T := le_of_finset_lem_89 T hT
      _ ≤ aux_decl_841 (S ∪ finsetDef_122 a) + aux_decl_841 (finsetDef_122 b) :=
          le_of_finset_lem_10 _ _
      _ ≤ aux_decl_841 S + aux_decl_841 (finsetDef_122 a) + aux_decl_841 (finsetDef_122 b) := by
          gcongr; exact le_of_finset_lem_10 _ _
      _ ≤ aux_decl_841 S + 2 * ht a + 2 * ht b := by
          gcongr
          · exact aux_sym_8866 a
          · exact aux_sym_8866 b
  have habc := hA F hd w hw0 h_step_6783
  have hu_le : ht u ≤ ht w + ht a := by
    have : u = w / a := by rw [hw]; field_simp
    rw [this]; exact aux_le_lem_9477 w a
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have h_step_25672 := aux_sym_6339 a
  have h_step_1978 := aux_sym_6339 b
  have h_step_42514 := le_of_finset_lem_129 S
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_step_4046 := abs_nonneg A
  nlinarith [mul_nonneg h_step_4046 h_step_25672, mul_nonneg h_step_4046 h_step_1978, mul_nonneg h_step_4046 h_step_42514]

end AuxNs3019
