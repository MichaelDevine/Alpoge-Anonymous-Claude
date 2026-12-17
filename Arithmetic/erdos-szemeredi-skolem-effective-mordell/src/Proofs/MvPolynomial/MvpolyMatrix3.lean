import Proofs.Measure.MeasureMatrixComplexEq2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq
import Proofs.General.AuxModule3

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

theorem aux_lem_23667 : mvpolyMatrixComplexDef_24 := fun g => ⟨auxDef_1742 g 2, by
  unfold auxDef_1742
  positivity, fun _ h _ _ => complex_eq_of_mvpoly_eval_lem_2 h two_ne_zero even_two⟩

theorem aux_lem_25577 : matrixComplexDef_188 := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := aux_sym_4990.aux_lem_29120 h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := complex_ne_zero_lem_57 (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := complex_ne_zero_lem_57 (M := 2) h a'
  obtain ⟨l, hl⟩ := eq_of_complex_lem_706 h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [matrixComplexDef_77, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * complexDef_561 b) (mul_ne_zero d₀ (ne_zero_of_complex_lem_37 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, complex_eq_lem_304]
  rfl

end AuxNs4304
