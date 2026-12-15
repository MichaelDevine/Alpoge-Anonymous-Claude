module
public import Proofs.AbelianHeights.IntegralAbelianHeightsEq
public import Proofs.ArtinGalois.IntegralArtinGaloisFinrank
public import Proofs.ArtinGalois.IntegralArtinGaloisEqPart2

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

private theorem finrank_card_le_lem_62 (matrixDef_584 : IsWittSubspaceExistsPred60) (h_step_hyp_39602 : WittSubspaceStruct194)
    (sum : IsFinPlaceFinrankNcardExistsPred) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (facts : DiscrFinrankLogStruct6 G) (fibre : IsWittSubspaceLePred134 G)
    {F : Type} [Field F] [NumberField F] (a b c : F) (H : ℕ) (hc : c ≠ 0) (h_le_hyp_11060 : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (s : Finset (F × F))
    (hs : ∀ p ∈ s, p ∈ absDef_568 a b c ∧ p.1 * p.2 ≠ 0) :
    s.card ≤ finrank ℚ F * (coreArithmeticDef_2220 G (finrank ℚ F) H + 1) := by
  obtain ⟨CoreArithmeticNs812, h_card_hyp_78, hh⟩ := id matrixDef_584
  set d := finrank ℚ F with hd
  set L := coreArithmeticDef_2220 G d H with hL
  by_contra hlt
  push Not at hlt
  obtain ⟨P, h_inj_hyp_2, hPs, h_mono_hyp_28⟩ := inj_mono_card_mem_lem (fun p : F × F => logHeightFinrankDef_6 a b p.1) s
  have hn : 0 < s.card := by omega
  have h_eq_hyp_7744 : ∀ i, (P i).2 ^ 2 = (P i).1 ^ 3 + a * (P i).1 + b := fun i => (hs _ (hPs i)).1.1
  have h_abs_le_hyp_186 : ∀ i j, i ≤ j → logHeightFinrankDef_6 a b (P i).1 ≤ logHeightFinrankDef_6 a b (P j).1 :=
    fun i j hij => h_mono_hyp_28 hij
  set u := (P ⟨0, hn⟩).1 / (P ⟨0, hn⟩).2 with h_step_hyp_27284
  have hu : u ≠ 0 := by
    have h0 := (hs _ (hPs ⟨0, hn⟩)).2
    exact div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
  set a' := u ^ 4 * a with h_step_hyp_32384
  set b' := u ^ 6 * b with h_step_hyp_42872
  have h_ne_zero_hyp_1698 : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0 := by
    have : 4 * a' ^ 3 + 27 * b' ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  let Q : Fin s.card → F × F := fun i => (u ^ 2 * (P i).1, u ^ 3 * (P i).2)
  have h_step_hyp_59266 : ∀ i, (Q i).2 ^ 2 = (Q i).1 ^ 3 + a' * (Q i).1 + b' := fun i => by
    simp only [Q, a', b']
    linear_combination u ^ 6 * h_eq_hyp_7744 i
  have h_mem_hyp_2872 : ∀ i, logHeightFinrankDef_6 a' b' (Q i).1 = logHeightFinrankDef_6 a b (P i).1 := fun i =>
    (hh F a b _ _ (h_eq_hyp_7744 i) hΔ).2.2.1 u hu
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)
  have h_step_hyp_7706 : ∀ W, logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ W → ht a' + ht b' ≤ 100 * (1 + W) := by
    intro W hW
    calc ht a' + ht b' ≤ 100 * (1 + logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1) :=
          (h_step_hyp_39602 F a b _ _ (h_eq_hyp_7744 ⟨0, hn⟩) hΔ).2
      _ ≤ 100 * (1 + W) := by linarith
  have h_step_hyp_28530 : ∀ i W, logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ W → logHeightFinrankDef_6 a b (P i).1 ≤ W →
      ht (Q i).1 + ht (Q i).2 ≤ 10100 * (1 + W) := by
    intro i W h0 hi
    have h := (h_step_hyp_39602 F a' b' _ _ (h_step_hyp_59266 i) h_ne_zero_hyp_1698).1
    rw [h_mem_hyp_2872] at h
    have hm := h_step_hyp_7706 W h0
    linarith
  let S : ℕ → Set F := fun i => {a', b', c} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let MatrixLinearNs650 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone MatrixLinearNs650 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_step_hyp_32⟩ := finrank_exists_of_mono_lem MatrixLinearNs650 hmono (L + 1)
  have h2 : j * (L + 1) + L + 1 = (j + 1) * (L + 1) := by ring
  have h1 : (j + 1) * (L + 1) ≤ d * (L + 1) := Nat.mul_le_mul_right _ hj
  set i₀ := j * (L + 1) with h_step_hyp_46296
  have hi₀ : i₀ + L < s.card := by omega
  set K := MatrixLinearNs650 i₀ with h_step_hyp_22068
  have h_step_hyp_6244 : ∀ i : Fin s.card, i.val ≤ i₀ + L → (Q i).1 ∈ K ∧ (Q i).2 ∈ K := by
    intro i hi
    have hlt : i.val < (j + 1) * (L + 1) := by omega
    have hm : (Q i).1 ∈ MatrixLinearNs650 ((j + 1) * (L + 1)) ∧ (Q i).2 ∈ MatrixLinearNs650 ((j + 1) * (L + 1)) :=
      ⟨IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inl rfl⟩),
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, hlt, Or.inr rfl⟩)⟩
    rw [← h_step_hyp_32] at hm
    exact hm
  have h_mem_hyp_2090 : a' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert _ _))
  have h_mem_hyp_3388 : b' ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h_le_hyp_15204 : c ∈ K :=
    IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  let h_mvpoly_poly_hyp_122 : K := ⟨a', h_mem_hyp_2090⟩
  let wittSumDef_2 : K := ⟨b', h_mem_hyp_3388⟩
  let IsTensorLiouvilleLePred : K := ⟨c, h_le_hyp_15204⟩
  let idx : Fin (L + 1) → Fin s.card := fun k => ⟨i₀ + k.val, by have := k.isLt; omega⟩
  have hidx : ∀ k, (idx k).val ≤ i₀ + L := fun k => by have := k.isLt; simp only [idx]; omega
  let pt : Fin (L + 1) → K × K := fun k =>
    (⟨(Q (idx k)).1, (h_step_hyp_6244 _ (hidx k)).1⟩, ⟨(Q (idx k)).2, (h_step_hyp_6244 _ (hidx k)).2⟩)
  have hinj : Function.Injective pt := by
    intro k k' h
    simp only [pt, Prod.mk.injEq, Subtype.mk.injEq, Q] at h
    have e1 : (P (idx k)).1 = (P (idx k')).1 := mul_left_cancel₀ (pow_ne_zero 2 hu) h.1
    have e2 : (P (idx k)).2 = (P (idx k')).2 := mul_left_cancel₀ (pow_ne_zero 3 hu) h.2
    have := congrArg Fin.val (h_inj_hyp_2 (Prod.ext e1 e2))
    simp only [idx] at this
    exact Fin.ext (by omega)
  set W := logHeightFinrankDef_6 a b (P (idx 0)).1 with h_step_hyp_22118
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := (hh F a b _ _ (h_eq_hyp_7744 (idx 0)) hΔ).1
  have h_step_hyp_23418 : logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ W := h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx])
  have h_le_hyp_13230 : ∀ k, W ≤ logHeightFinrankDef_6 a b (P (idx k)).1 := fun k => h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx])
  have cardSumDef_10 : ∀ z : K, ht z = ht (z : F) := fun z => (abelian_heights_eq_lem_2120 matrixDef_584 (algebraMap K F) z).symm
  have hm := h_step_hyp_7706 W h_step_hyp_23418
  have hab : ht h_mvpoly_poly_hyp_122 + ht wittSumDef_2 ≤ 10100 * (1 + W) := by
    rw [cardSumDef_10, cardSumDef_10]
    change ht a' + ht b' ≤ _
    linarith
  have h_ne_zero_hyp_1428 : 4 * h_mvpoly_poly_hyp_122 ^ 3 + 27 * wittSumDef_2 ^ 2 ≠ 0 := by
    intro h
    apply h_ne_zero_hyp_1698
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have h_ne_zero_hyp_564 : IsTensorLiouvilleLePred ≠ 0 := fun h => hc (congrArg Subtype.val h)
  have h_le_hyp_11340 : ht IsTensorLiouvilleLePred ≤ H := by rw [cardSumDef_10]; exact h_le_hyp_11060
  have key := artin_galois_prop_of_finrank_lem_4 h_step_hyp_39602 sum hG facts fibre d H h_mvpoly_poly_hyp_122 wittSumDef_2 IsTensorLiouvilleLePred (((↑) : K → F) ⁻¹' S i₀)
    (Set.range pt) W (Submodule.finrank_le K.toSubalgebra.toSubmodule) h_ne_zero_hyp_564 h_le_hyp_11340 h_ne_zero_hyp_1428
    (artin_galois_eq_lem_1584 (S i₀)) h_prod_ne_zero_hyp_6 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [cardSumDef_10]
    have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · rcases hz with hz | hz | hz <;> rw [hz]
      · linarith [hnn b']
      · linarith [hnn a']
      · linarith
    · have hq := h_step_hyp_28530 i W h_step_hyp_23418 (h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).2]
    · have hq := h_step_hyp_28530 i W h_step_hyp_23418 (h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [hnn (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_step_hyp_32274 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + h_mvpoly_poly_hyp_122 * (pt k).1 + wittSumDef_2 := by
      apply Subtype.ext
      simpa [pt, h_mvpoly_poly_hyp_122, wittSumDef_2] using h_step_hyp_59266 (idx k)
    refine ⟨h_step_hyp_32274, ?_, fun w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb h_step_hyp_5452 => ?_⟩
    · have hw := (hh K h_mvpoly_poly_hyp_122 wittSumDef_2 _ _ h_step_hyp_32274 h_ne_zero_hyp_1428).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change W ≤ logHeightFinrankDef_6 a' b' (Q (idx k)).1
      rw [h_mem_hyp_2872]
      exact h_le_hyp_13230 k
    · exact artin_galois_le_of_fin_place_lem_10 K (hs _ (hPs (idx k))).1.2 (a' := h_mvpoly_poly_hyp_122) (b' := wittSumDef_2) (c' := IsTensorLiouvilleLePred)
        (x' := (pt k).1) rfl rfl rfl rfl w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb h_step_hyp_5452

theorem artin_galois_eq_lem_450 : IsWittSubspaceEqPred720 := by
  intro matrixDef_584 h_step_hyp_39602 sum G G' hGG' facts fibre F _ _ a b c H hc h_le_hyp_11060 hΔ
  set L := coreArithmeticDef_2220 G (finrank ℚ F) H with hL
  have hsub : absDef_568 a b c ⊆ {p ∈ absDef_568 a b c | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have h_eq_hyp_1326 : {p ∈ absDef_568 a b c | p.1 * p.2 ≠ 0}.encard ≤ (finrank ℚ F * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htf.toFinset.card ≤ finrank ℚ F * (L + 1) := finrank_card_le_lem_62 matrixDef_584 h_step_hyp_39602 sum hGG'.1 facts fibre a b c H hc h_le_hyp_11060 hΔ htf.toFinset
      (fun p hp => primeSpectrumIdealPrimeDef ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (absDef_568 a b c).encard
      ≤ ({p ∈ absDef_568 a b c | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (finrank ℚ F * (L + 1) : ℕ) + 5 := add_le_add h_eq_hyp_1326 (ncard_abs_eq_zero_lem_14 a b)
    _ = ((finrank ℚ F * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring
    _ ≤ (G' (finrank ℚ F + H) : ℕ∞) := Nat.cast_le.mpr (core_arithmetic_le_lem_4798 hGG' _ H)

end Corollaries.Integral
