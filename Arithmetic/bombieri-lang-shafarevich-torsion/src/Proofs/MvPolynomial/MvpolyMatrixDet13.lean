import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler2

open MvPolynomial aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_4033

theorem aux_lem_2116 : AuxNs376.AuxNs6543 → intermediateFieldDerivationAlgHomDef_6 → intermediateFieldDerivationMatrixDef_4 := by
  intro lm aux_sym_572 k E _ _ _ _ p τ T fg tb t
  obtain ⟨M, x, x0, aux_sym_1504, aux_sym_502, aux_sym_1703⟩ := aux_sym_9015.first fg t
  obtain ⟨δ, hδ⟩ := (aux_sym_572 k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, aux_sym_1504, aux_sym_502⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (aux_sym_1504 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.aux_sym_7565 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, aeval x (X 0 : MvPolynomial (Fin (M + 1)) k) / x (b₀ b) ^ 1 = x 0 / x (b₀ b) := fun b => by rw [aeval_X, pow_one]
  choose S s aux_sym_3836 using fun b => aux_sym_9015.aux_sym_3750 (A := Y.aux_sym_7565 b) (P := fun σ => aux_sym_9015.aux_sym_2504 p (Y.aux_sym_7565 b) (x 0 / x (b₀ b)) σ) fun q u => by
    obtain ⟨z, a, l, aux_sym_7014, aux_sym_619, -, aux_sym_2634, aux_sym_6603⟩ := h b q u
    rw [← w]
    exact aux_sym_9015.aux_decl_367 rfl (aux_sym_9015.aux_decl_178 Y.intermediate_field_fld_3 Y.x_zero (Y.x_ne b)) hδ q ((w b).trans_ne (div_ne_zero (aux_sym_1504 _) (aux_sym_1504 _))) (fun i => ⟨(aux_sym_7014 i).1, (aux_sym_7014 i).2.1⟩) aux_sym_619 aux_sym_2634 (aux_sym_6603 0)
  choose D z d using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  refine ⟨q, fun ν => Y.aux_sym_7565 (e.symm ν).1, fun ν => x 0 / x (b₀ (e.symm ν).1), fun ν => D (e.symm ν), fun ν => z (e.symm ν), fun ν =>
    ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩, m _ 0, div_ne_zero (aux_sym_1504 _) (aux_sym_1504 _), fun a u => ?_, (d _).1⟩, (d _).2.1,
      (d _).2.2.trans_ne (pow_ne_zero _ (s _ _ (e.symm ν).2.2).1)⟩, fun O o => ?_⟩
  · rcases eq_or_ne a 0 with rfl | n
    · rw [mul_zero]
      exact zero_mem _
    · obtain ⟨i, rfl⟩ := aux_sym_1703 a u n
      show x 0 / x (b₀ (e.symm ν).1) * x i ∈ Y.aux_sym_7565 (e.symm ν).1
      rw [x0, one_div, ← div_eq_inv_mul]
      exact m _ i
  · obtain ⟨b, c⟩ := aux_sym_9015.aux_lem_401 Y.x_ne O o
    obtain ⟨σ, u, v⟩ := aux_sym_3836 b O c
    refine e.symm.surjective.exists (p := fun ν => (∀ a ∈ Y.aux_sym_7565 ν.1, a ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1) |>.1 ⟨⟨b, σ, u⟩, c, ?_⟩
    exact (congrArg O.valuation (d ⟨b, σ, u⟩).2.2).trans ((map_pow _ _ _).trans ((congrArg (· ^ p) v).trans (one_pow p)))

end aux_sym_4033
