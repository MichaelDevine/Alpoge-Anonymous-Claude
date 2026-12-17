import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_sym_5978 : AuxNs3396 := by
  intro hC L K _ _ _ hK T hT
  have aux_sym_6833 : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.aux_sym_1031
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : aux_sym_9762 L K, P.aux_sym_61 f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.aux_sym_61 f := by
    intro f hf
    have aux_sym_1305 : f ≠ 0 := fun h => aux_sym_6833 f hf 0 (by rw [h, map_zero])
    have h := (hC.aux_sym_5160 L K f (aux_sym_6833 f hf)).2
    rw [hf, IntermediateField.finrank_top, AuxNs84.aux_sym_5160, Finsupp.sum, Nat.cast_one] at h
    simp only [aux_sym_171 hC.fld_2726 aux_sym_1305] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (aux_decl_448 L f).support.erase P) fun Q _ => le_max_left 0 (-Q.aux_sym_61 f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (aux_decl_448 L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.aux_sym_61 f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (aux_sym_171 hC.fld_2726 aux_sym_1305 Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (aux_sym_6833 T hT c)
  have aux_sym_8380 : T ≠ 0 := by simpa using z 0
  obtain ⟨I, aux_sym_7635, aux_sym_4725⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [aux_sym_9762.aux_eq_lem_15486 _ hC.aux_sym_7194 (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.aux_sym_61 (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using aux_sym_7635
    · rw [sub_eq_add_neg, I.aux_lem_25731 hC aux_sym_8380, aux_sym_7635]
      rw [I.aux_sym_285 hC.aux_sym_7194, hC.fld_124 _ _ I c hc, aux_sym_7635]
      norm_num
  have fin : ∀ l c, (P l).aux_sym_61 (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.fld_124 _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).aux_lem_25731 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.alg_hom_lem_99 hC (.inr (aux_sym_4725 Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (aux_sym_9762.aux_sym_61 · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (aux_sym_9762.aux_sym_61 · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (aux_sym_9762.aux_sym_61 · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.aux_sym_4124 L K T (aux_sym_6833 T hT)
    have h := hC.fld_1093 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, AuxNs84.aux_sym_377,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.fld_1197 _ _ _ Q T⁻¹ (by rw [Q.aux_eq_lem_15486 hC.aux_sym_7194 aux_sym_8380, aux_sym_7635, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.aux_sym_285 hC.aux_sym_7194, Q.aux_eq_lem_15486 hC.aux_sym_7194 (pow_ne_zero 2 aux_sym_8380), Q.aux_lem_108 hC.aux_sym_7194 aux_sym_8380, aux_sym_7635]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.fld_1197 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, aux_sym_9762.aux_lem_603 _ hC.aux_sym_7194]

end aux_sym_5167.AuxNs6291.AuxNs2339
