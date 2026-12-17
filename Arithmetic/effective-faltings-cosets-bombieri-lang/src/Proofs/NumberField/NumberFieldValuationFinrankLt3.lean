module

public import Proofs.NumberField.NumberFieldFinrankAlgHom8
public import Proofs.NumberField.NumberFieldPlaceValuation16
public import Proofs.NumberField.NumberFieldValuationLogLt

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

variable {F : Type} [Field F] [NumberField F]

private theorem aux_lt_lem_1133 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem aux_lt_lem_1294 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (aux_lt_lem_1133 y⁻¹).subset fun v aux_sym_6589 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at aux_sym_6589 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 aux_sym_6589

private theorem aux_lt_lem_1155 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : aux_sym_9305 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [aux_sym_9305, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold aux_sym_9305 at h
  omega

private theorem aux_lt_lem_308 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : auxDef_10480 v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [auxDef_10480, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold auxDef_10480 at h
  omega

private theorem finrank_ideal_mem_of_finset_lem_4 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (aux_sym_9305 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * aux_sym_5075 y := by
  rw [aux_sym_5075, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => hT v ?_).symm
  exact aux_lt_lem_1155 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul aux_sym_6589))

private theorem finrank_ideal_mem_of_finset_lem_2 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (auxDef_10480 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * idealLogDef y := by
  rw [idealLogDef, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => hT v ?_).symm
  exact aux_lt_lem_308 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul aux_sym_6589))

private noncomputable def sumDef_111 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, aux_sym_9305 v (z - p i) + auxDef_10480 v z + ∑ i, aux_sym_9305 v (w - q i) + auxDef_10480 v w

open scoped Classical in
private theorem finset_sum_le_lem_115 {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h_step_52168 : ∀ v ∉ S, auxDef_6652 v p q) {z w : F}
    (h_step_2415 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    aux_decl_781 (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + aux_decl_841 S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (h_step_2415 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have aux_sym_5944 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (aux_lt_lem_1133 z).union ((aux_lt_lem_1133 w).union
      ((Set.finite_iUnion fun i => aux_lt_lem_1294 (hz i)).union
        (Set.finite_iUnion fun i => aux_lt_lem_1294 (hw i))))
  set T := aux_sym_5944.toFinset
  have h_step_51392 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v aux_sym_6589
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using aux_sym_6589
  have hK := aux_sym_5944.subset h_step_51392
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (sumDef_111 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v h_step_6579 h_step_36671
    have h2 : (2 : ℝ) ≤ sumDef_111 v p q z w := by
      exact_mod_cast aux_lem_6272 F M p q v z w hM (h_step_52168 v h_step_36671) h_step_2415 hwq hsq
        (h_step_51392 (hK.mem_toFinset.1 h_step_6579))
    nlinarith [hL v]
  have h_step_40890 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (sumDef_111 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v aux_sym_6589 => (Finset.mem_filter.1 aux_sym_6589).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v aux_sym_6589 => hlocal v (Finset.mem_filter.1 aux_sym_6589).1
      (Finset.mem_filter.1 aux_sym_6589).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v aux_sym_6589
    exact aux_sym_5944.mem_toFinset.2 (h_step_51392 (hK.mem_toFinset.1 (Finset.mem_filter.1 aux_sym_6589).1))
  have hsplit : ∑ v ∈ T, (sumDef_111 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, aux_sym_5075 (z - p i) + idealLogDef z + ∑ i, aux_sym_5075 (w - q i) +
        idealLogDef w) := by
    simp only [sumDef_111, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => finrank_ideal_mem_of_finset_lem_4 fun v h => ?_)
      (finrank_ideal_mem_of_finset_lem_2 fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => finrank_ideal_mem_of_finset_lem_4 fun v h => ?_))
      (finrank_ideal_mem_of_finset_lem_2 fun v h => ?_)
    exacts [aux_sym_5944.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), aux_sym_5944.mem_toFinset.2 (Or.inl h),
      aux_sym_5944.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), aux_sym_5944.mem_toFinset.2 (Or.inr (Or.inl h))]
  have aux_sym_6647 : ∑ i, aux_sym_5075 (z - p i) + idealLogDef z + ∑ i, aux_sym_5075 (w - q i) +
      idealLogDef w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(aux_lem_28195 F _).2 (hz i), (aux_lem_28195 F z).1,
      (aux_lem_28195 F _).2 (hw i), (aux_lem_28195 F w).1]
  have hmul := mul_le_mul_of_nonneg_left aux_sym_6647 hd.le
  calc aux_decl_781 (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', aux_decl_841]

private theorem aux_le_lem_8428 (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem aux_lem_27791 : auxDef_9246 := by
  intro G G' hG h_step_54407 g F _ _ M p q hM hMg hp hq hpg h_step_21268 z w h_step_2415 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun aux_sym_9412 : Fin M × Fin M => p aux_sym_9412.1 - p aux_sym_9412.2) ∪
    Finset.univ.image (fun aux_sym_9412 : Fin M × Fin M => q aux_sym_9412.1 - q aux_sym_9412.2) with hY
  have aux_sym_5417 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have h_step_43670 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, aux_sym_6339 (p i)]
    · linarith [h_step_21268 i, aux_sym_6339 (q i)]
    · linarith [log_le_lem_657 (p i) (p j), hpg i, hpg j]
    · linarith [log_le_lem_657 (q i) (q j), h_step_21268 i, h_step_21268 j]
  obtain ⟨S, hS, hunit⟩ := h_step_54407 F Y (2 * g + 1) h_step_43670
  have aux_sym_1515 {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (aux_sym_6589 : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v aux_sym_6589 y hy hy0).le
  have hsep : ∀ v ∉ S, auxDef_6652 v p q := fun v aux_sym_6589 =>
    ⟨fun i => aux_sym_1515 (by simp [hY]) aux_sym_6589, fun i => aux_sym_1515 (by simp [hY]) aux_sym_6589,
      fun i j hij => hunit v aux_sym_6589 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v aux_sym_6589 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun aux_sym_9412 : Fin M × Fin M => p aux_sym_9412.1 - p aux_sym_9412.2))
      (Finset.univ.image (fun aux_sym_9412 : Fin M × Fin M => q aux_sym_9412.1 - q aux_sym_9412.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun aux_sym_9412 : Fin M × Fin M => p aux_sym_9412.1 - p aux_sym_9412.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun aux_sym_9412 : Fin M × Fin M => p aux_sym_9412.1 - p aux_sym_9412.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_step_55426 : (Finset.univ.image fun aux_sym_9412 : Fin M × Fin M => q aux_sym_9412.1 - q aux_sym_9412.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have h_step_24407 : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.aux_le_lem_4309 g
    have hg2 : g ≤ G^[2] g := hG.1.aux_sym_582 2 g
    have h3 := hG.1.aux_sym_351 h2 hg2
    have h4 := hG.1.aux_sym_351 h3 (hG.1.aux_sym_582 3 g)
    have h5 := hG.1.aux_sym_351 h4 (hG.1.aux_sym_582 4 g)
    exact (aux_le_lem_8428 g).trans (hG.le h5 (by norm_num))
  have h_step_50900 : aux_decl_841 S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (finset_sum_le_lem_115 hM S hsep h_step_2415 hwq hsq).trans (by linarith)

end AuxNs3019.AuxNs1893
