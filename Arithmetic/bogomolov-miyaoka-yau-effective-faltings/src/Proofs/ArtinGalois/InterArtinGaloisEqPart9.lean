import Proofs.ArtinGalois.InterLift

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_980 : IsArtinGaloisEqPred102 := by
  intro k l hF hM hP hG hL hE matrix_eq_zero_lem_168 hU hS h_step_hyp_11026 L Ω K _ _ _ _ _ t x ht hx B hB C₀ ι _ s₀ hs₀ a ha D hD
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨n, m, φ₀, hn, hm, hφ₀, hV⟩ := hU L Ω K t x ht hx D hD
  obtain ⟨-, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := matrix_eq_zero_lem_168 Ω K x hx
  obtain ⟨C, j, -, hT, hj, -⟩ := prop_fld_68 C₀ C₀ (insert φ₀ (D.support.biUnion fun T => T.1))
  obtain ⟨φ, rfl⟩ := hT φ₀ (Finset.mem_insert_self _ _)
  have hφ := (map_ne_zero _).1 hφ₀
  choose s' a1 _ a3 polynomial_rings_le_lem_1128 using fun T : D.support => C.lift T.1 fun a h =>
    hT a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨T.1, T.2, h⟩))
  obtain ⟨d, -, -, d2⟩ := hE L Ω _ t ht _ j C₀.y (core_arithmetic_eq_lem_9840 C₀).1
  have ha' : ∀ Q, a ≤ affineHeight L (j ∘ s₀) t Q := fun Q => by
    obtain ⟨P, hP⟩ := (d2 ι s₀ hs₀).1 Q
    exact hP ▸ ha P
  have hs : j ∘ s₀ ≠ 0 := artin_galois_ne_zero_lem_140 (j : C₀.F →+* C.F) hs₀
  rw [show algebraMap C₀.F K ∘ s₀ = algebraMap C.F K ∘ (j ∘ s₀) from funext fun i => (hj _).symm]
  generalize j ∘ s₀ = s at hs ha'
  obtain ⟨Φ₀, c₀⟩ := artin_galois_exists_lem_578 hs
  choose Φ' c' using fun T => artin_galois_exists_lem_578 (a3 T)
  have c1 := c₀.mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion Φ'))
  have c2 := fun T => (c' T).mono ((Finset.subset_biUnion_of_mem Φ' (Finset.mem_univ T)).trans
    (Finset.subset_union_right (s₁ := Φ₀)))
  obtain ⟨σ, hσ, hz⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c1 (core_arithmetic_eq_lem_300 Ω φ + ∑ T : D.support, m T • matrix_eq_of_mvpoly_poly_lem_14 Ω (s' T)).support
  obtain ⟨e1, e2⟩ := hM L Ω _ t ht ι s hs D.support _ s' (fun T => m T) φ σ _ _ (fun _ => 1) c1 c2 hσ hφ rfl
    (fun y => or_iff_not_imp_left.2 fun h => hz y (Finsupp.mem_support_iff.2 h))
    (fun b => ⟨one_ne_zero, fun V h e he => by
      obtain ⟨V', hV'⟩ := hL _ K (algebraMap C.F K) V
      have := hV V' ((l.under L Ω t ht K V').1.2 ⟨b, fun c hc => by
        rw [IsScalarTower.algebraMap_apply Ω C.F K, hV']
        exact h c hc⟩) (fun T => (e T).1) fun T => ⟨(e T).2, a1 T _ ▸ (map_ne_zero _).2 (he T).1, fun u hu => by
          have := (hV' _).2 ((he T).2 ⟨u, hu⟩)
          rwa [map_div₀, a1, a1] at this⟩
      rw [← hV']
      simpa [a1] using this⟩) (by simpa [matrix_linear_eq_zero_lem_146] using (ArtinGaloisNs282.mvpoly_poly_eq_lem_20 (k.artin_galois_eq_lem_4804 ht)).1)
  simp only [map_one, matrix_linear_eq_zero_lem_146, (ArtinGaloisNs282.mvpoly_poly_eq_lem_20 (k.artin_galois_eq_lem_4804 ht)).2, zero_mul, add_zero] at e2
  have matrix_linear_eq_lem_9940 : ((core_arithmetic_eq_lem_300 Ω φ + ∑ T : D.support, m T • matrix_eq_of_mvpoly_poly_lem_14 Ω (s' T)).deg_ne_lem : ℝ) = ∑ T : D.support, m T * (matrix_eq_of_mvpoly_poly_lem_14 Ω (s' T)).deg_ne_lem := by
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 Ω _ φ hφ, zero_add]
    induction (Finset.univ : Finset D.support) using Finset.induction_on with
    | empty => simp [SchemesCurvesNs8.deg_ne_lem]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, Int.cast_add, ih,
        Int.cast_add]
  generalize core_arithmetic_eq_lem_300 Ω φ + ∑ T : D.support, m T • matrix_eq_of_mvpoly_poly_lem_14 Ω (s' T) = E at e1 e2 matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : a * E.deg_ne_lem ≤ E.sum fun y i => i * affineHeight L s t y := by
    rw [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (ha' y) (Int.cast_nonneg (e1 y)))
  have lin : ∀ N, n * B N D = ∑ T : D.support, m T * B N (Finsupp.single T.1 1) := fun N => by
    rw [Finset.sum_coe_sort D.support fun T => m T * B N (Finsupp.single T 1)]
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_one (D T), ← smul_eq_mul (D T), ← Finsupp.smul_single, map_smul, Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast (hm T).symm
  have r1 : finrank Ω⟮C.y⟯ C.F * (n * B (convex_measure_eq_lem_120 K t) D) = E.deg_ne_lem := by
    rw [lin, matrix_linear_eq_lem_9940, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← polynomial_rings_le_lem_1128, h_step_hyp_11026 L Ω K t x ht hx B hB C _ _ (a3 T), Int.cast_mul]
  have r2 : finrank Ω⟮C.y⟯ C.F * (n * B (IsSubmoduleIffPred (algebraMap C.F K ∘ s)) D) = ∑ T : D.support, m T * abelian_heights_le_lem_14 L t (s' T) s σ := by
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← polynomial_rings_le_lem_1128, hS L Ω K t x ht hx B hB, hB.abelian_heights_le_lem_14 C c1 (c2 T) hσ]
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (core_arithmetic_eq_lem_9840 C).2)) (Nat.cast_pos.2 hn)
  rw [r2, mul_left_comm (n : ℝ), mul_left_comm, r1]
  exact matrix_linear_eq_lem_662.trans e2

theorem artin_galois_eq_lem_10394 : IsArtinGaloisEqPred370 := by
  intro k hF hN hP hG hV matrix_eq_zero_lem_168 hS h_step_hyp_11026 hK L Ω K _ _ _ _ _ t x ht hx B hB
  obtain ⟨⟨C₁⟩, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := matrix_eq_zero_lem_168 Ω K x hx
  refine ⟨hS L Ω K t x ht hx B hB, fun T D hD => ?_, fun F _ _ _ _ _ y hy ι _ s hs => ?_⟩
  · obtain ⟨C, -, -, hT, -⟩ := prop_fld_68 C₁ C₁ T.1
    obtain ⟨s, -, -, a2, a3⟩ := C.lift T hT
    simpa [a3] using hK L Ω K t x ht hx B hB C _ s a2 0 (fun P => ((hF L Ω _ t ht _ s a2).1 P).2.2.2.2.2) D hD
  refine ⟨h_step_hyp_11026 L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs, fun κ _ s' hs' => ?_, hK L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs,
    fun hd => ?_⟩
  · obtain ⟨Φ, c1, c2⟩ := artin_galois_exists_lem_32 hs hs'
    obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hG L Ω F t ht ι s hs Φ ∅ c1
    refine ⟨Z, matrix_linear_mem_lem_1776, fun l hl σ e => ?_⟩
    have hσ : CoreArithmeticNs3170 L t Φ s σ := e ▸ (matrix_linear_ne_zero_lem_38 l hl).1
    exact ⟨hσ.1, (artin_galois_eq_lem_1258 k hN ht hs hσ.1 hσ.2.1).1, hB.abelian_heights_le_lem_14 ⟨F, y, hy⟩ c1 c2 hσ⟩
  · obtain ⟨Φ, c1⟩ := artin_galois_exists_lem_578 hs
    obtain ⟨σ, hσ, -⟩ := core_arithmetic_eventually_of_abs_lem hP hG ht c1 ∅
    obtain ⟨c, hc⟩ := hV L Ω F t ht ι s hs Φ σ c1 hσ hd
    exact ⟨c, fun n => ⟨hN L Ω F t ht ι s hs n, (hc n).trans_eq (by rw [← hB.abelian_heights_le_lem_14 ⟨F, y, hy⟩ c1 c1 hσ])⟩⟩

end Arithmetic2.Parshin.Inter
