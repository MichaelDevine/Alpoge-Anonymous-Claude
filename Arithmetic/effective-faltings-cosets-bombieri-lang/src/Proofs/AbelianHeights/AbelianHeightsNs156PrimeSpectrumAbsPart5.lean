module

public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942
public import Proofs.AbelianHeights.MatrixLinearNs1572FinPlaceIdeal
public import Proofs.AbelianHeights.MatrixLinearNs1572AbelianHeightsNe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

variable {F : Type} [Field F] [NumberField F]

private theorem prime_spectrum_val_abs_lt_lem_2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem prime_spectrum_val_abs_lt_lem_4 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (prime_spectrum_val_abs_lt_lem_2 y⁻¹).subset fun v core_arithmetic_eq_lem_15176 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at core_arithmetic_eq_lem_15176 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 core_arithmetic_eq_lem_15176

private theorem val_lt_of_prime_spectrum_lem_28 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : primeSpectrumValPrimeSpectrumDef v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [primeSpectrumValPrimeSpectrumDef, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold primeSpectrumValPrimeSpectrumDef at h
  omega

private theorem val_lt_of_prime_spectrum_lem_12 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : IsMatrixLinearExistsPred462 v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [IsMatrixLinearExistsPred462, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold IsMatrixLinearExistsPred462 at h
  omega

private theorem ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (primeSpectrumValPrimeSpectrumDef v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * valDef_12 y := by
  rw [valDef_12, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => hT v ?_).symm
  exact val_lt_of_prime_spectrum_lem_28 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul core_arithmetic_eq_lem_15176))

private theorem ideal_norm_ideal_mem_of_prime_spectrum_val_lem_2 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (IsMatrixLinearExistsPred462 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * IsPrimeSpectrumIdealNormIdealLtPred y := by
  rw [IsPrimeSpectrumIdealNormIdealLtPred, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => hT v ?_).symm
  exact val_lt_of_prime_spectrum_lem_12 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul core_arithmetic_eq_lem_15176))

private noncomputable def primeSpectrumDef_44 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, primeSpectrumValPrimeSpectrumDef v (z - p i) + IsMatrixLinearExistsPred462 v z + ∑ i, primeSpectrumValPrimeSpectrumDef v (w - q i) + IsMatrixLinearExistsPred462 v w

open scoped Classical in
private theorem sum_le_of_prime_spectrum_lem_4 {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h_step_hyp_58940 : ∀ v ∉ S, IsValPrimeSpectrumNePred v p q) {z w : F}
    (h_norm_lt_hyp_2 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    IsPrimeSpectrumIdealNormIdealExistsPred40 (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + primeSpectrumIdealNormIdealDef_10 S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (h_norm_lt_hyp_2 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have IsConvexMeasureExistsPred82 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (prime_spectrum_val_abs_lt_lem_2 z).union ((prime_spectrum_val_abs_lt_lem_2 w).union
      ((Set.finite_iUnion fun i => prime_spectrum_val_abs_lt_lem_4 (hz i)).union
        (Set.finite_iUnion fun i => prime_spectrum_val_abs_lt_lem_4 (hw i))))
  set T := IsConvexMeasureExistsPred82.toFinset
  have h_ne_hyp_420 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v core_arithmetic_eq_lem_15176
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using core_arithmetic_eq_lem_15176
  have hK := IsConvexMeasureExistsPred82.subset h_ne_hyp_420
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (primeSpectrumDef_44 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v h_step_hyp_7498 h_mem_hyp_2832
    have h2 : (2 : ℝ) ≤ primeSpectrumDef_44 v p q z w := by
      exact_mod_cast abelian_heights_eq_lem_614 F M p q v z w hM (h_step_hyp_58940 v h_mem_hyp_2832) h_norm_lt_hyp_2 hwq hsq
        (h_ne_hyp_420 (hK.mem_toFinset.1 h_step_hyp_7498))
    nlinarith [hL v]
  have h_card_hyp_132 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (primeSpectrumDef_44 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v core_arithmetic_eq_lem_15176 => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => hlocal v (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).1
      (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v core_arithmetic_eq_lem_15176
    exact IsConvexMeasureExistsPred82.mem_toFinset.2 (h_ne_hyp_420 (hK.mem_toFinset.1 (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).1))
  have hsplit : ∑ v ∈ T, (primeSpectrumDef_44 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, valDef_12 (z - p i) + IsPrimeSpectrumIdealNormIdealLtPred z + ∑ i, valDef_12 (w - q i) +
        IsPrimeSpectrumIdealNormIdealLtPred w) := by
    simp only [primeSpectrumDef_44, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 fun v h => ?_)
      (ideal_norm_ideal_mem_of_prime_spectrum_val_lem_2 fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 fun v h => ?_))
      (ideal_norm_ideal_mem_of_prime_spectrum_val_lem_2 fun v h => ?_)
    exacts [IsConvexMeasureExistsPred82.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), IsConvexMeasureExistsPred82.mem_toFinset.2 (Or.inl h),
      IsConvexMeasureExistsPred82.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), IsConvexMeasureExistsPred82.mem_toFinset.2 (Or.inr (Or.inl h))]
  have witt_subspace_eq_zero_lem_174 : ∑ i, valDef_12 (z - p i) + IsPrimeSpectrumIdealNormIdealLtPred z + ∑ i, valDef_12 (w - q i) +
      IsPrimeSpectrumIdealNormIdealLtPred w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(log_height_eq_lem_54 F _).2 (hz i), (log_height_eq_lem_54 F z).1,
      (log_height_eq_lem_54 F _).2 (hw i), (log_height_eq_lem_54 F w).1]
  have hmul := mul_le_mul_of_nonneg_left witt_subspace_eq_zero_lem_174 hd.le
  calc IsPrimeSpectrumIdealNormIdealExistsPred40 (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', primeSpectrumIdealNormIdealDef_10]

private theorem abelian_heights_le_lem_936 (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem abelian_heights_eq_lem_2682 : IsCoreArithmeticEqPred1950 := by
  intro G G' hG h_step_hyp_61488 g F _ _ M p q hM hMg hp hq hpg h_step_hyp_23992 z w h_norm_lt_hyp_2 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun mvpolyPolyAbsDef_78 : Fin M × Fin M => p mvpolyPolyAbsDef_78.1 - p mvpolyPolyAbsDef_78.2) ∪
    Finset.univ.image (fun mvpolyPolyAbsDef_78 : Fin M × Fin M => q mvpolyPolyAbsDef_78.1 - q mvpolyPolyAbsDef_78.2) with hY
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have h_eq_hyp_7622 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, log_height_le_lem_88 (p i)]
    · linarith [h_step_hyp_23992 i, log_height_le_lem_88 (q i)]
    · linarith [abelian_heights_le_lem_870 (p i) (p j), hpg i, hpg j]
    · linarith [abelian_heights_le_lem_870 (q i) (q j), h_step_hyp_23992 i, h_step_hyp_23992 j]
  obtain ⟨S, hS, hunit⟩ := h_step_hyp_61488 F Y (2 * g + 1) h_eq_hyp_7622
  have zmodDef_48 {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (core_arithmetic_eq_lem_15176 : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v core_arithmetic_eq_lem_15176 y hy hy0).le
  have hsep : ∀ v ∉ S, IsValPrimeSpectrumNePred v p q := fun v core_arithmetic_eq_lem_15176 =>
    ⟨fun i => zmodDef_48 (by simp [hY]) core_arithmetic_eq_lem_15176, fun i => zmodDef_48 (by simp [hY]) core_arithmetic_eq_lem_15176,
      fun i j hij => hunit v core_arithmetic_eq_lem_15176 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
                                                  Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v core_arithmetic_eq_lem_15176 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
                             Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun mvpolyPolyAbsDef_78 : Fin M × Fin M => p mvpolyPolyAbsDef_78.1 - p mvpolyPolyAbsDef_78.2))
      (Finset.univ.image (fun mvpolyPolyAbsDef_78 : Fin M × Fin M => q mvpolyPolyAbsDef_78.1 - q mvpolyPolyAbsDef_78.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun mvpolyPolyAbsDef_78 : Fin M × Fin M => p mvpolyPolyAbsDef_78.1 - p mvpolyPolyAbsDef_78.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun mvpolyPolyAbsDef_78 : Fin M × Fin M => p mvpolyPolyAbsDef_78.1 - p mvpolyPolyAbsDef_78.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_step_hyp_62604 : (Finset.univ.image fun mvpolyPolyAbsDef_78 : Fin M × Fin M => q mvpolyPolyAbsDef_78.1 - q mvpolyPolyAbsDef_78.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_le_hyp_6800 : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.core_arithmetic_le_lem_2840 g
    have hg2 : g ≤ G^[2] g := hG.1.core_arithmetic_le_lem_262 2 g
    have h3 := hG.1.tensor_liouville_le_lem_8 h2 hg2
    have h4 := hG.1.tensor_liouville_le_lem_8 h3 (hG.1.core_arithmetic_le_lem_262 3 g)
    have h5 := hG.1.tensor_liouville_le_lem_8 h4 (hG.1.core_arithmetic_le_lem_262 4 g)
    exact (abelian_heights_le_lem_936 g).trans (hG.le h5 (by norm_num))
  have h_step_hyp_57512 : primeSpectrumIdealNormIdealDef_10 S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (sum_le_of_prime_spectrum_lem_4 hM S hsep h_norm_lt_hyp_2 hwq hsq).trans (by linarith)

end Corollaries.AbelianHeightsNs156
