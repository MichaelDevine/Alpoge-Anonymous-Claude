import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

namespace aux_sym_5167.aux_sym_6426.Field
open MvPolynomial aux_sym_5167.aux_sym_6426.AuxNs3439 NumberField Height Module

theorem aux_eq_lem_1133 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (aux_sym_378 c 1 x y k) = aux_sym_378 c 1 (i x) (i y) k := by simp [aux_sym_378]

theorem aeval_eq_zero_of_mvpoly_ring_hom_lem_2 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem aux_sym_9480 {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + aux_sym_4206 n) ^ 6 + (J + aux_sym_4206 n) ^ 3 + aux_sym_4206 n + (3 * n + 2) + 20 ≤ (J + aux_sym_4206 n) ^ 7 := by
  have a : 9 * n ≤ aux_sym_4206 n := Nat.le_self_pow (by norm_num) _
  have b : J + aux_sym_4206 n ≤ (J + aux_sym_4206 n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + aux_sym_4206 n) ^ 3 ≤ (J + aux_sym_4206 n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + aux_sym_4206 n) ^ 6 * 6 ≤ (J + aux_sym_4206 n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem aux_lem_25020 : auxDef_12817 := by
  intro e C G G' A hT hL aux_sym_5944 hC hU h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have aux_sym_6643 : 0 ≤ numberFieldExpDef_8 s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have aux_sym_1186 : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh aux_sym_1186 ⊢
  have aux_sym_5841 : (5 : ℝ) ≤ aux_decl_113 n := by exact_mod_cast (by unfold aux_decl_113; omega : 5 ≤ aux_decl_113 n)
  have num : (2 * (aux_sym_8643 G n + aux_sym_4206 n) ^ 6 + (aux_sym_8643 G n + aux_sym_4206 n) ^ 3 + aux_sym_4206 n + (3 * n + 2) + 20 : ℝ) ≤ (aux_sym_8643 G n + aux_sym_4206 n) ^ 7 := by
    exact_mod_cast aux_sym_9480 aux_sym_1186
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * aux_sym_8643 G n + 1)).sup fun p =>
    A p.1 (aux_sym_1700 n) p.2 (2 * aux_decl_113 n)) = S
  suffices h : logHeight s ≤ 2 * aux_decl_113 n * numberFieldExpDef_8 s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * aux_decl_113 n * S *
      (1 + G' (finrank ℚ F * aux_sym_8643 G n) * (1 + aux_sym_8643 G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (aux_sym_8643 G n + aux_sym_4206 n) ^ 6 + (aux_sym_8643 G n + aux_sym_4206 n) ^ 3 + aux_sym_4206 n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (aux_sym_8643 G n + aux_sym_4206 n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (aux_decl_113 n * S * (1 + G' (finrank ℚ F * aux_sym_8643 G n) * (1 + aux_sym_8643 G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have aux_sym_838 : (0 : ℝ) ≤ finrank ℚ F * (aux_sym_8643 G n + aux_sym_4206 n) ^ 6 := by positivity
  have aux_sym_2364 : (0 : ℝ) ≤ finrank ℚ F * (aux_sym_8643 G n + aux_sym_4206 n) ^ 3 := by positivity
  have aux_sym_7726 : (0 : ℝ) ≤ finrank ℚ F * aux_sym_4206 n := by positivity
  have aux_sym_8279 : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have aux_sym_9678 := mul_le_mul_of_nonneg_right aux_sym_5841 aux_sym_6643
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, aux_sym_10448, aux_sym_3836⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f aux_sym_10448 z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f aux_sym_10448 aux_sym_3836
  obtain ⟨E, _, _, aux_sym_4639, r', -, Φ', h_step_43071, cert⟩ := h_step_21241 F n Ψ c s b x y fr G f aux_sym_5944 aux_sym_10448 ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine aux_sym_10106 _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (aeval_eq_zero_of_mvpoly_ring_hom_lem_2 _ ?_) (funext (aux_eq_lem_1133 (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ aux_sym_4639.1)
  have aux_sym_6060 : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.aux_sym_4779, fr.inf, fr.sum, fr.aux_sym_1139,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, aux_eq_lem_1133], aeval_eq_zero_of_mvpoly_ring_hom_lem_2 i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, h_step_43071, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact aux_sym_6060.point.2.2
  have aux_sym_10683 : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have aux_sym_3308 := h_step_11541 M n Ψ c _ _ _ _ aux_sym_6060 (aux_sym_8643 G n) f _ aux_sym_10448 hj (h_step_256 n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) aux_sym_10683
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f aux_sym_10448.1 (aux_sym_1700 n) _ (2 * aux_decl_113 n) aux_sym_10448.2.2 M rfl (i x) (ae ▸ aux_sym_10683)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at aux_sym_3308 ln
  rcases aux_sym_3308 with aux_sym_3308 | aux_sym_3308
  · have := mul_le_mul_of_nonneg_left aux_sym_3308 d0.le
    linarith
  have aux_sym_2908 : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (aux_sym_1700 n) (finrank ℚ M) (2 * aux_decl_113 n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * aux_sym_8643 G n) * (1 + aux_sym_8643 G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (aux_sym_1700 n) p.2 (2 * aux_decl_113 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 aux_sym_10448.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * aux_sym_8643 G n) := by positivity
    have a := mul_le_mul_of_nonneg_left aux_sym_4639.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * aux_sym_8643 G n) * aux_sym_8643 G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have aux_sym_3759 : (0 : ℝ) ≤ aux_decl_113 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) aux_sym_3759
  have a3 := mul_le_mul_of_nonneg_left (h_step_42554 F M i s p.2.1) aux_sym_3759
  have aux_sym_6438 : (aux_decl_113 n : ℝ) * (1 / (((2 * aux_decl_113 n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at aux_sym_3308
  have aux_sym_6135 : ht x ≤ 2 * (aux_decl_113 n * (numberFieldExpDef_8 s / finrank ℚ F)) + 2 * (aux_sym_8643 G n + aux_sym_4206 n) ^ 6 + 2 * (aux_decl_113 n * (S *
      ((1 + G' (finrank ℚ F * aux_sym_8643 G n) * (1 + aux_sym_8643 G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have aux_sym_1912 := mul_le_mul_of_nonneg_left aux_sym_6135 d0.le
  have a7 : finrank ℚ F * (aux_decl_113 n * (numberFieldExpDef_8 s / finrank ℚ F)) = aux_decl_113 n * numberFieldExpDef_8 s := by field_simp
  linarith

end aux_sym_5167.aux_sym_6426.Field
