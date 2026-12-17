import Proofs.IntermediateField.IntermediateFieldValuationSubmodule5
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module
open scoped NNReal

theorem aux_lem_29588 : auxDef_896 := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε aux_sym_3176 h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v aux_sym_6589 => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (aux_lem_23.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v aux_sym_6589).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (aux_le_lem_10575 _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, aux_decl_224, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, aux_sym_2418⟩ := hP M P H
  obtain ⟨N', -, q, aux_sym_2971⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', aux_sym_3176.mono p, rfl⟩ _ ⟨N', aux_sym_3176.mono q, rfl⟩ _ ⟨H, aux_sym_3176, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ aux_sym_3176, c _ (aux_sym_3176.mono p), c _ (aux_sym_3176.mono q), (hH F M η e).1 _ _ _ aux_sym_2418, (hH F M η e).1 _ _ _ aux_sym_2971]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z aux_sym_3176
  refine ⟨a * n, ?_⟩
  have := aux_sym_7037.add (aux_sym_7037.aux_lem_143 hn a) ha
  rwa [aux_sym_2418, aux_sym_2971, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end aux_sym_5167.AuxNs727.AuxNs266
