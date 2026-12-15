import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_2756 : IsArtinGaloisEqPred820 := by
  intro h_step_hyp_55878 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch polynomial_rings_eq_lem_148 ρ e M H h_log_hyp_526 hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (h_step_hyp_55878 L Ω K t x ht hx W G _ _).1 polynomial_rings_eq_lem_148.span hw
      have h1 := (polynomial_rings_eq_lem_148.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (val_ne_zero_lem_58.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem (M ⟨n, hn⟩) V
        obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := h_log_hyp_526 V hV _ u hu
        rw [map_one, artin_galois_eq_lem_2674, one_le_div₀ (artin_galois_lt_lem_786 _ V), ← prime_iff_lem_2.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact artin_galois_iff_lem_378.mp abelianHeightsDef_260⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [complexAnalyticDef_128] at hj
        · simp [complexAnalyticDef_38 j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem artin_galois_eq_lem_940 : IsArtinGaloisEqPred1132 := by
  intro h_step_hyp_52294 formHeight h_step_hyp_49500 h_eq_hyp_2228 h_step_hyp_55878 h_step_hyp_1486 h_step_hyp_9172 h_step_hyp_13192 h_step_hyp_6654 h_step_hyp_12804 h_step_hyp_37082 polynomialRingsDef_310 h_eq_hyp_8652 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS h_log_hyp_526 hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := formHeight L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := h_eq_hyp_2228 ρ
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := h_step_hyp_1486 L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, polynomial_rings_eq_lem_148⟩ := h_step_hyp_9172 L Ω K t x ht hx B hB W G D (core_arithmetic_le_lem_2850 (core_arithmetic_le_lem_4728.mp hS))
  obtain ⟨s1, s2⟩ := h_step_hyp_6654 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 ρ o e M ho (core_arithmetic_le_lem_4728.mp hS)
  rw [← s2, ← s1.right hB]
  refine h_step_hyp_52294 K W (ArtinGaloisNs28 K) ⟨B, convex_measure_eq_lem_120 K t, H, EffectiveForm L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    h_step_hyp_49500 L Ω K t x ht hx B hB, artin_galois_eq_lem_9440, fun _ _ => artin_galois_eq_lem_3242, fun _ _ h => artin_galois_eq_lem_7022 h, fun E h => ⟨linear_recurrence_eq_lem_360 E h, hH E h⟩,
    ⟨hp, (hH _ linear_recurrence_eq_lem_836).trans_eq (hB.symm _ _)⟩, polynomial_rings_eq_lem_148.bot, fun A A' h hr => ?_,
    (h_step_hyp_12804 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    h_eq_hyp_8652 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 hT, hPos L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 ρ e' M' H h_log_hyp_526 hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold artinGaloisDef_56 at hr; linarith
      exact_mod_cast this
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => complexAnalyticDef_38 ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr abelianHeightsDef_260)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (h_step_hyp_55878 L Ω K t x ht hx W G A w).1 polynomial_rings_eq_lem_148.span complexAnalyticDef_38
    obtain ⟨a1, a2⟩ := polynomial_rings_eq_lem_148.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_step_hyp_13192 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 A A' h
    have r1 : ∀ C, artinGaloisDef_56 A (j C) = finrank K C := fun C => by rw [artinGaloisDef_56, (a3 C).2.2]; push_cast; ring
    have r2 : artinGaloisDef_56 A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := h_step_hyp_37082 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := h_step_hyp_13192 L Ω K t x ht hx B hB W G D c ch polynomial_rings_eq_lem_148 ⊥ Q bot_le
    simp only [polynomial_rings_eq_lem_148.bot.1, polynomial_rings_eq_lem_148.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := polynomialRingsDef_310 L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (mvpoly_poly_eq_lem_1986 i)⟩, by simpa only [a2] using polynomial_rings_eq_lem_4406⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
