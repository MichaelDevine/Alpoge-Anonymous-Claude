import Proofs.IntermediateField.IntermediateFieldValuationMatrix11

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_10474 : auxDef_6575 := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.aux_sym_5632
  obtain ⟨X⟩ := k.aux_lem_30523 (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := aux_lem_18817 hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.aux_sym_2993 L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, aux_sym_2616, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, aux_sym_10718, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using aux_sym_2616 c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (aux_sym_10718 i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.alg_hom_le_lem _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.fld_1753 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, aux_sym_10146⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := aux_sym_10146 _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.aux_ne_zero_lem_266 hC.fld_1474
    have a3 : x.aux_decl_218 0 (s i / x.aux_sym_350 ^ low s x) := by
      have := x.aux_sym_1014 hC.aux_sym_7194 ((f1 x).2.1 i) (b := x.aux_sym_350 ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.aux_eq_lem_11419 hC.aux_sym_7194 hp, x.aux_eq_lem_12895 hC.fld_1474, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have aux_sym_6438 := x.aux_lem_14900 hC a3 n
    rw [← c2, show φ / x.aux_sym_350 ^ (n * low s x) = c • (a * (s i / x.aux_sym_350 ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.aux_lem_119 hC c (by simpa using x.aux_sym_1014 hC.aux_sym_7194 a1 aux_sym_6438),
      x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 a1 aux_sym_6438, x.aux_lem_531 hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.aux_sym_350 ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, aux_sym_10718, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have aux_sym_2337 := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / nnrealISupDef M (auxDef_1682 M s) i = r := fun i => by
      rw [hr i, ← (aux_sym_10718 i).2, mul_div_cancel_right₀ _ (aux_sym_2337 i)]
    have := S.pos
    have hm : σ * φ ∈ aux_sym_2217 Ω ((n + 1) • aux_sym_6598 Ω s) := (hC.aux_sym_3971 Ω F _ _).2 fun x => by
      have := x.aux_sym_1014 hC.aux_sym_7194 ((hC.aux_sym_3971 Ω F _ _).1 hσ.2.1 x) ((hC.aux_sym_3971 Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [aux_sym_10002, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end aux_sym_5167.AuxNs6225.Inter
