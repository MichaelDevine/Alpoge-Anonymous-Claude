import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_10016 : IsArtinGaloisEqPred1036 := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨X⟩ := k.zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := artin_galois_exists_lem_578 hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.val_fld_1706 L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, linear_recurrence_eq_lem_228, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, artin_galois_eq_lem_10278, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using linear_recurrence_eq_lem_228 c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (artin_galois_eq_lem_10278 i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.artin_galois_exists_lem_4 _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.val_fld_3990 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, matrix_linear_eq_lem_12938⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := matrix_linear_eq_lem_12938 _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    have a3 : x.suppSumProdDef 0 (s i / x.polynomial_rings_exists_lem_18 ^ low s x) := by
      have := x.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((f1 x).2.1 i) (b := x.polynomial_rings_exists_lem_18 ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 hp, x.matrix_linear_exists_lem_1188 hC.val_fld_3306, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have polynomial_rings_le_lem_1128 := x.artin_galois_prop_lem_1450 hC a3 n
    rw [← c2, show φ / x.polynomial_rings_exists_lem_18 ^ (n * low s x) = c • (a * (s i / x.polynomial_rings_exists_lem_18 ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.val_eq_of_prime_spectrum_ideal_lem hC c (by simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 a1 polynomial_rings_le_lem_1128),
      x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 a1 polynomial_rings_le_lem_1128, x.artin_galois_eq_zero_lem_8 hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.polynomial_rings_exists_lem_18 ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, artin_galois_eq_lem_10278, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have core_arithmetic_le_lem_1400 := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / artinGaloisDef_732 M (IsArtinGaloisNeZeroPred2 M s) i = r := fun i => by
      rw [hr i, ← (artin_galois_eq_lem_10278 i).2, mul_div_cancel_right₀ _ (core_arithmetic_le_lem_1400 i)]
    have := S.pos
    have hm : σ * φ ∈ matrixDef_200 Ω ((n + 1) • matrix_eq_of_mvpoly_poly_lem_14 Ω s) := (hC.val_fld_2362 Ω F _ _).2 fun x => by
      have := x.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((hC.val_fld_2362 Ω F _ _).1 hσ.2.1 x) ((hC.val_fld_2362 Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [artinGaloisDef_1494, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end Arithmetic2.Parshin.Inter
