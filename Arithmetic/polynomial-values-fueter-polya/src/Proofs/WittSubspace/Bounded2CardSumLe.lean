module
public import Proofs.AbelianHeights.Bounded2LogHeightFinrank

@[expose] public section

namespace Arithmetic2.V.Bounded2

open AbcStatement NumberField Height Module Polynomial

noncomputable def IsCardSumLePred8 (d : ℕ) (M : ℤ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-M) M).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

theorem card_nat_deg_le_lem (d : ℕ) (M : ℤ) : (IsCardSumLePred8 d M).card ≤ (2 * M.toNat + 1) ^ (d + 1) := by
  refine Finset.card_image_le.trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (by omega) _

theorem nat_deg_le_lem_262 {d : ℕ} {M : ℤ} {p : ℤ[X]} (hp : p ∈ IsCardSumLePred8 d M) :
    p.natDegree ≤ d := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.1 i.2

theorem combinatorics_graph_mem_of_coeff_nat_deg_lem_4 {d : ℕ} {M : ℤ} {p : ℤ[X]} (hd : p.natDegree ≤ d) (hc : ∀ i, |p.coeff i| ≤ M) :
    p ∈ IsCardSumLePred8 d M := by
  refine Finset.mem_image.2 ⟨fun i => p.coeff i, Fintype.mem_piFinset.2 fun i => ?_, ?_⟩
  · exact Finset.mem_Icc.2 (abs_le.1 (hc i))
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))]
    exact (as_sum_range' p (d + 1) (Nat.lt_succ_of_le hd)).symm

theorem exp_norm_le_of_log_height_lem {F : Type*} [Field F] [NumberField F] {z : F} {B : ℝ}
    (hz : logHeight₁ z ≤ B) (φ : F →+* ℂ) : ‖φ z‖ ≤ Real.exp B := by
  rw [NumberField.logHeight₁_eq] at hz
  set v := InfinitePlace.mk φ
  have core_arithmetic_eq_lem_15176 : (v z).posLog ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (w z).posLog := by
    calc (v z).posLog ≤ (v.mult : ℝ) * (v z).posLog := by
          have : (1 : ℝ) ≤ v.mult := by exact_mod_cast v.one_le_mult
          nlinarith [Real.posLog_nonneg (x := v z)]
      _ ≤ _ := Finset.single_le_sum (f := fun w : InfinitePlace F => (w.mult : ℝ) * (w z).posLog)
          (fun w _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ v)
  have hfin : 0 ≤ ∑ᶠ w : FinitePlace F, (w z).posLog := finsum_nonneg fun w => Real.posLog_nonneg
  have diff_on_diff_exists_lem_8 : Real.log ‖φ z‖ ≤ B := by
    rw [← InfinitePlace.apply]
    exact (Real.posLog_apply ▸ le_max_right _ _ : Real.log _ ≤ _).trans (by linarith)
  rcases eq_or_lt_of_le (norm_nonneg (φ z)) with h | h
  · rw [← h]; positivity
  · exact (Real.log_le_iff_le_exp h).1 diff_on_diff_exists_lem_8

theorem finrank_exp_exists_of_log_height_lem {F : Type*} [Field F] [NumberField F] [DecidableEq F] {z : F} {B : ℝ}
    (hz : logHeight₁ z ≤ B) :
    ∃ n ∈ Finset.Icc 1 ⌊Real.exp B⌋₊, ∃ p ∈ IsCardSumLePred8 (finrank ℚ F)
        ⌈max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F *
          ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ)⌉,
      z ∈ ((p.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (n : F)) := by
  obtain ⟨n, core_arithmetic_le_lem_1142, hnle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ z
  have hmul : mulHeight₁ z ≤ Real.exp B := by
    rw [logHeight₁_eq_log_mulHeight₁] at hz
    exact (Real.log_le_iff_le_exp (mulHeight₁_pos z)).1 hz
  have hnB : (n : ℝ) ≤ Real.exp B := hnle.trans hmul
  refine ⟨n, Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 core_arithmetic_le_lem_1142, Nat.le_floor hnB⟩, minpoly ℤ ((n : F) * z),
    ?_, ?_⟩
  · set w := (n : F) * z
    have hnorm : ∀ φ : F →+* ℂ, ‖φ w‖ ≤ Real.exp B * Real.exp B := fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul hnB (exp_norm_le_of_log_height_lem hz φ) (norm_nonneg _) (Real.exp_pos B).le
    have mvpoly_poly_coeff_eq_lem_106 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine combinatorics_graph_mem_of_coeff_nat_deg_lem_4 ?_ fun i => ?_
    · have IsPolyCoeffNatDegLePred6 := minpoly.natDegree_le (A := ℚ) w
      rwa [mvpoly_poly_coeff_eq_lem_106, natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℚ))] at IsPolyCoeffNatDegLePred6
    · have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hnorm i
      rw [mvpoly_poly_coeff_eq_lem_106, coeff_map] at hc
      have hc' : ((|(minpoly ℤ w).coeff i| : ℤ) : ℝ) ≤
          max (Real.exp B * Real.exp B) 1 ^ finrank ℚ F * ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ) := by
        rw [Int.cast_abs]
        simpa [Rat.norm_cast_real, Int.norm_eq_abs] using hc
      exact Int.cast_le.1 (hc'.trans (Int.le_ceil _))
  · refine Finset.mem_image.2 ⟨(n : F) * z, Multiset.mem_toFinset.2 ?_, ?_⟩
    · rw [mem_roots ((minpoly.monic hint).map _).ne_zero, IsRoot, eval_map, ← aeval_def]
      exact minpoly.aeval ℤ _
    · exact mul_div_cancel_left₀ z (Nat.cast_ne_zero.2 core_arithmetic_le_lem_1142)

theorem witt_subspace_eq_lem_2220 : IsLogHeightFinrankNcardExistsPred4 := by
  intro d B
  set M : ℤ := ⌈max (Real.exp B * Real.exp B) 1 ^ d * (d.choose (d / 2) : ℝ)⌉
  refine ⟨⌊Real.exp B⌋₊ * (2 * M.toNat + 1) ^ (d + 1) * d, ?_⟩
  intro F _ _ hd
  subst hd
  classical
  set S : Finset F := (Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ IsCardSumLePred8 (finrank ℚ F) M).biUnion
    fun q => (q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)
  have hsub : {z : F | logHeight₁ z ≤ B} ⊆ S := fun z hz => by
    obtain ⟨n, hn, p, hp, h_norm_lt_hyp_2⟩ := finrank_exp_exists_of_log_height_lem hz
    exact Finset.mem_biUnion.2 ⟨(n, p), Finset.mem_product.2 ⟨hn, hp⟩, h_norm_lt_hyp_2⟩
  have hcard : S.card ≤ ⌊Real.exp B⌋₊ * (2 * M.toNat + 1) ^ (finrank ℚ F + 1) * finrank ℚ F := by
    refine Finset.card_biUnion_le.trans ?_
    have hq : ∀ q ∈ Finset.Icc 1 ⌊Real.exp B⌋₊ ×ˢ IsCardSumLePred8 (finrank ℚ F) M,
        ((q.2.map (algebraMap ℤ F)).roots.toFinset.image fun w => w / (q.1 : F)).card ≤
          finrank ℚ F := fun q hq => by
      refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (card_roots' _).trans ((natDegree_map_le).trans
        (nat_deg_le_lem_262 (Finset.mem_product.1 hq).2))
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_nat_deg_le_lem _ _))
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub S.finite_toSet).trans ((Set.ncard_coe_finset S).le.trans hcard)

end Arithmetic2.V.Bounded2
