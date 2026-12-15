import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_13672 : CoreArithmeticNs1992 := by
  intro hC L K _ _ _ hK T hT
  have core_arithmetic_le_lem_4224 : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ → ∀ c, f ≠ algebraMap L K c := by
    rintro _ h c rfl
    obtain ⟨x, hx, -⟩ := hK.prime_spectrum_abs_mem_lem
    rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)] at h
    obtain ⟨d, rfl⟩ := IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_top (x := x))
    exact hx (isAlgebraic_algebraMap d)
  have one : ∀ f : K, IntermediateField.adjoin L {f} = ⊤ →
      ∃ P : Place L K, P.nat_deg_exists_lem f = -1 ∧ ∀ Q, Q ≠ P → 0 ≤ Q.nat_deg_exists_lem f := by
    intro f hf
    have linear_recurrence_eq_lem_96 : f ≠ 0 := fun h => core_arithmetic_le_lem_4224 f hf 0 (by rw [h, map_zero])
    have h := (hC.artinGaloisDef_748 L K f (core_arithmetic_le_lem_4224 f hf)).2
    rw [hf, IntermediateField.finrank_top, SchemesCurvesNs8.artinGaloisDef_748, Finsupp.sum, Nat.cast_one] at h
    simp only [supp_eq_lem hC.val_fld_6160 linear_recurrence_eq_lem_96] at h
    obtain ⟨P, hP, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hP] at h
    have h2 := Finset.sum_nonneg (s := (core_arithmetic_eq_lem_300 L f).support.erase P) fun Q _ => le_max_left 0 (-Q.nat_deg_exists_lem f)
    refine ⟨P, by omega, fun Q hQ => not_lt.mp fun h3 => ?_⟩
    have h4 := Finset.single_le_sum (s := (core_arithmetic_eq_lem_300 L f).support.erase P) (fun Q _ => le_max_left 0 (-Q.nat_deg_exists_lem f))
      (Finset.mem_erase.mpr ⟨hQ, Finsupp.mem_support_iff.mpr (supp_eq_lem hC.val_fld_6160 linear_recurrence_eq_lem_96 Q ▸ h3.ne)⟩)
    omega
  have z : ∀ c, T - algebraMap L K c ≠ 0 := fun c => sub_ne_zero.mpr (core_arithmetic_le_lem_4224 T hT c)
  have MatrixLinearNs2180 : T ≠ 0 := by simpa using z 0
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := one T hT
  choose P p1 p2 using fun c => one (T - algebraMap L K c)⁻¹ (by
    rw [eq_top_iff, ← hT, IntermediateField.adjoin_simple_le_iff]
    simpa using add_mem (inv_mem (IntermediateField.mem_adjoin_simple_self L (T - algebraMap L K c)⁻¹))
      (IntermediateField.algebraMap_mem _ c))
  simp only [Place.artin_galois_eq_lem_9850 _ hC.val_eq_lem_308 (z _), neg_inj, neg_nonneg] at p1 p2
  have inf : ∀ c, I.nat_deg_exists_lem (T - algebraMap L K c) = -1 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simpa using core_arithmetic_le_lem_4728
    · rw [sub_eq_add_neg, I.core_arithmetic_eq_lem_19856 hC MatrixLinearNs2180, core_arithmetic_le_lem_4728]
      rw [I.artin_galois_eq_lem_102 hC.val_eq_lem_308, hC.val_fld_270 _ _ I c hc, core_arithmetic_le_lem_4728]
      norm_num
  have fin : ∀ l c, (P l).nat_deg_exists_lem (T - algebraMap L K c) = if l = c then 1 else 0 := fun l c => by
    split_ifs with h
    · exact h ▸ p1 l
    · have h1 := hC.val_fld_270 _ _ (P l) _ (sub_ne_zero.mpr h)
      rw [show T - algebraMap L K c = algebraMap L K (l - c) + (T - algebraMap L K l) by rw [map_sub]; ring,
        (P l).core_arithmetic_eq_lem_19856 hC ((map_ne_zero _).mpr (sub_ne_zero.mpr h)) (by rw [h1, p1]; norm_num), h1]
  have all : ∀ Q, Q ≠ I → ∃ l, Q = P l := fun Q hQ => ⟨Q.val T, not_not.mp fun h => by
    have h1 := (Q.core_arithmetic_eq_lem_11278 hC (.inr (core_arithmetic_le_lem_2850 Q hQ))).resolve_left (z _)
    have h2 := p2 _ Q h
    omega⟩
  refine ⟨fun o => o.elim I P, ⟨?_, fun Q => ?_⟩, inf, fin, ?_⟩
  · rintro (_ | l) (_ | l') h
    · rfl
    · exact absurd ((inf l').symm.trans ((congrArg (Place.nat_deg_exists_lem · _) h).trans (p1 l'))) (by norm_num)
    · exact absurd ((inf l).symm.trans ((congrArg (Place.nat_deg_exists_lem · _) h.symm).trans (p1 l))) (by norm_num)
    · simpa using (fin l l').symm.trans ((congrArg (Place.nat_deg_exists_lem · _) h).trans (p1 l'))
  · rcases eq_or_ne Q I with rfl | h
    · exact ⟨none, rfl⟩
    · obtain ⟨l, rfl⟩ := all Q h
      exact ⟨some l, rfl⟩
  · obtain ⟨D, hD⟩ := hC.val_fld_2444 L K T (core_arithmetic_le_lem_4224 T hT)
    have h := hC.val_fld_2456 L K ⟨T, D, hD⟩
    rw [show Frame.K ⟨T, D, hD⟩ = Finsupp.single I (-2) from Finsupp.ext fun Q => ?_, SchemesCurvesNs8.deg_ne_lem,
      Finsupp.sum_single_index rfl] at h
    · omega
    rcases eq_or_ne Q I with rfl | h
    · rw [hC.val_fld_2682 _ _ _ Q T⁻¹ (by rw [Q.artin_galois_eq_lem_9850 hC.val_eq_lem_308 MatrixLinearNs2180, core_arithmetic_le_lem_4728, neg_neg]), Finsupp.single_eq_same]
      simp [D.leibniz_inv, hD, Q.artin_galois_eq_lem_102 hC.val_eq_lem_308, Q.artin_galois_eq_lem_9850 hC.val_eq_lem_308 (pow_ne_zero 2 MatrixLinearNs2180), Q.artin_galois_eq_lem_18 hC.val_eq_lem_308 MatrixLinearNs2180, core_arithmetic_le_lem_4728]
    · obtain ⟨l, rfl⟩ := all Q h
      rw [hC.val_fld_2682 _ _ _ _ _ (p1 l), Finsupp.single_eq_of_ne h]
      simp [hD, Place.artin_galois_eq_zero_lem_10 _ hC.val_eq_lem_308]

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
