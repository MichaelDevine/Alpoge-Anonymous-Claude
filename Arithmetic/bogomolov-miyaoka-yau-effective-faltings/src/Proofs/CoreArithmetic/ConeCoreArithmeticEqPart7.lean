import Proofs.ArtinGalois.ConeIdeal2

namespace Arithmetic2.MilnorWood.Cone
open AbcStatement NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

theorem core_arithmetic_eq_lem_8872 : IsCoreArithmeticEqPred192 := by
  intro present card_le_lem_860 G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, sumDef_588⟩ := present.wittPrimeDef X hs
  have h₁ : s ≤ G^[2] s := hG.core_arithmetic_le_lem_262 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := artin_galois_le_lem_2676 hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := CoreArithmeticNs2252.artin_galois_prop_lem_1898 h₀ hx top hT (s := G^[2] s) ⟨sumDef_588.1.trans h₂, fun b => artin_galois_prop_lem_3028 h₂ (sumDef_588.2 b)⟩
  have gen : MatrixLinearNs768.IsWittSubspaceMemPred14 (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : CoreArithmeticNs62 X.K E) := fun f hf =>
    hz f (artin_galois_prop_lem_3028 h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (artin_galois_prop_lem_3028 h₃ hf)).2.1 b
  have inv : AlgOfSize s X.τ b → AlgOfSize (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ artin_galois_prop_lem_3028
    (hG.up (i := 1) le_rfl (by norm_num)) (witt_subspace_eq_of_mvpoly_poly_lem_350.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * matrixLinearDef_1496 X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := card_le_lem_860 E
  have mono : Real.log (w.bound (factorial_2 (G (G^[2] s)))) ≤ Real.log (w.bound (factorial_2 (G' s))) := by
    obtain ⟨c, hc⟩ : factorial_2 (G (G^[2] s)) ∣ factorial_2 (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (factorial_2 (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, diff_on_diff_exists_lem_8⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨core_arithmetic_eq_lem_15176, hinv⟩ := val hb (artin_galois_prop_lem_3028 h₁ hsize)
  · obtain ⟨u, i, hu, matrix_eq_zero_lem_168, h⟩ := pair _ (X.idealDef_2 x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ artin_galois_prop_lem_3028 h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO h_step_hyp_50426 => (diff_on_diff_exists_lem_8 O hO h_step_hyp_50426).imp fun u hu => ⟨0, by rw [CoreArithmeticNs2252.matrix_det_le_lem_14]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [det_sum_eq_of_poly_finrank_lem, combinatorics_graph_eq_lem_4364, matrix_linear_eq_lem_226] using (hw j).trans (bound w _ 1).1
    simp only [CoreArithmeticNs2252.matrix_det_le_lem_14, det_sum_eq_of_poly_finrank_lem, combinatorics_graph_eq_lem_4364, matrix_linear_eq_lem_226, artin_galois_eq_lem_8770] at matrix_eq_zero_lem_168 h
    refine ⟨u, ⟨fun l => artin_galois_prop_lem_3028 h₃ (hT ▸ hu l), matrix_eq_zero_lem_168⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 core_arithmetic_eq_lem_15176)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have coeff_ne_zero_of_val_lem := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) (right_ne_zero_of_mul coeff_ne_zero_of_val_lem), Real.log_pow] at hl
    have hc : w.IsAbelianHeightsExistsPred190 (z.val ∘ u) ≤ w.logNorm := by
      unfold Place.IsAbelianHeightsExistsPred190
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold CoreArithmeticNs2252.artinGaloisDef_38
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.idealDef_2 x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ artin_galois_prop_lem_3028 h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO h_step_hyp_50426 => (hreg O hO h_step_hyp_50426).imp
        fun u hu => ⟨hu.1, by rw [CoreArithmeticNs2252.matrix_det_le_lem_14]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [det_sum_eq_of_poly_finrank_lem, matrix_linear_eq_lem_226] using hw j
    refine ⟨u, ⟨fun l => artin_galois_prop_lem_3028 h₃ (hT ▸ hu.1 l), CoreArithmeticNs2252.matrix_det_le_lem_14 h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [CoreArithmeticNs2252.matrix_det_le_lem_14, det_sum_eq_of_poly_finrank_lem, combinatorics_graph_eq_lem_4364, artin_galois_eq_lem_3004, matrix_linear_eq_lem_226, artin_galois_eq_lem_8770, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.combinatoricsGraphDef_72 z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end Arithmetic2.MilnorWood.Cone
