import Proofs.General.AuxLemmas463
import Proofs.Matrix.MatrixComplexDerivLe2
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.Matrix.MatrixComplexFinsetDefs

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6654 MvPolynomial

private theorem eq_of_matrix_complex_lem_144 {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g)) :
    matrixComplexDef_77 N Ω (aux_sym_5201 Ω a) = ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) • fun b => complexDef_561 b * aux_sym_296 N Ω a b := by
  funext b
  have e := congrFun (aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h b) (.inl (.inl true))
  simp only [complexDerivDef_40, complexDef_294, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10,
    aux_sym_5662, one_mul] at e
  rw [matrixComplexDef_77, e, Pi.smul_apply, smul_eq_mul, aux_eq_lem_13289 h, sum_lem_80 h.1, ← mul_assoc, mul_mul_mul_comm,
    ← eq_of_complex_lem_376, neg_add_cancel, aux_eq_lem_5886, one_mul]

theorem aux_lem_23948 : mvpolyMatrixComplexDef_38 auxDef_2937 := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := aux_sym_4990.aux_lem_29120 h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (matrixComplexDef_77 N τ (aux_sym_5201 τ a)) G = 0 ↔
      eval (fun b => complexDef_561 b * aux_sym_296 N τ a b) G = 0 := by
    rw [eq_of_matrix_complex_lem_144 h, eval_eq_lem_43 hG, mul_eq_zero_iff_left (pow_ne_zero _ (ne_zero_of_complex_lem_37 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (AuxNs6166.eval (x := fun a b => complexDef_561 b * aux_sym_296 N τ a b) (w := 1)
    (fun b => (AuxNs6166.const _).mul (aux_lem_24613 h even b)) hG).aux_ne_zero_lem_225 h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [aux_decl_185, complex_eq_lem_304, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end AuxNs4304
