module
public import Proofs.CombinatoricsGraph.IntegralNcardAbsEq
public import Proofs.ArtinGalois.IntegralFinrankExistsMono
public import Proofs.ArtinGalois.IntegralArtinGaloisEq
public import Proofs.ArtinGalois.IntegralLogHeightLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

theorem artin_galois_eq_lem_1584 {F : Type} [Field F] [NumberField F] (S : Set F) :
    IntermediateField.adjoin ℚ (((↑) : IntermediateField.adjoin ℚ S → F) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  congr 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, IntermediateField.subset_adjoin ℚ S hz⟩, hz, rfl⟩⟩

private theorem log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private theorem card_eq_zero_lem_34 (matrixDef_584 : IsWittSubspaceExistsPred60) (facts : ArtinGaloisNs2138)
    (sum : ∀ d, IsFinPlaceDiscrFinrankExistsPred {d} fun C L => L + C) (d c : ℕ) (hc : c ≠ 0) : ∃ L : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ a b : F, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ s : Finset (F × F), (∀ p ∈ s, p ∈ absDef_568 a b (c : F) ∧ p.1 * p.2 ≠ 0) →
        s.card ≤ d * (L + 1) := by
  obtain ⟨CoreArithmeticNs812, h_card_hyp_78, hh⟩ := id matrixDef_584
  obtain ⟨L, hL⟩ := FinrankStruct52 matrixDef_584 facts sum d c hc (CoreArithmeticNs812 + CoreArithmeticNs812 ^ 2)
  refine ⟨L, fun F _ _ hd a b hΔ s hs => ?_⟩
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
  have h_step_hyp_7706 : ∀ H, logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ H → ht a' + ht b' ≤ CoreArithmeticNs812 * (1 + H) := by
    intro H hH
    calc ht a' + ht b' ≤ CoreArithmeticNs812 * (1 + logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1) :=
          (hh F a b _ _ (h_eq_hyp_7744 ⟨0, hn⟩) hΔ).2.2.2.1
      _ ≤ CoreArithmeticNs812 * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) h_card_hyp_78
  have h_step_hyp_28530 : ∀ i H, logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ H → logHeightFinrankDef_6 a b (P i).1 ≤ H →
      ht (Q i).1 + ht (Q i).2 ≤ (CoreArithmeticNs812 + CoreArithmeticNs812 ^ 2) * (1 + H) := by
    intro i H h0 hi
    have h := (hh F a' b' _ _ (h_step_hyp_59266 i) h_ne_zero_hyp_1698).2.1
    rw [h_mem_hyp_2872] at h
    have hm := h_step_hyp_7706 H h0
    calc ht (Q i).1 + ht (Q i).2 ≤ CoreArithmeticNs812 * (1 + ht a' + ht b' + logHeightFinrankDef_6 a b (P i).1) := h
      _ ≤ CoreArithmeticNs812 * (1 + CoreArithmeticNs812 * (1 + H) + H) := mul_le_mul_of_nonneg_left (by linarith) h_card_hyp_78
      _ = (CoreArithmeticNs812 + CoreArithmeticNs812 ^ 2) * (1 + H) := by ring
  let S : ℕ → Set F := fun i => {a', b'} ∪ {z | ∃ j : Fin s.card, j.val < i ∧ (z = (Q j).1 ∨ z = (Q j).2)}
  let MatrixLinearNs650 : ℕ → IntermediateField ℚ F := fun i => IntermediateField.adjoin ℚ (S i)
  have hmono : Monotone MatrixLinearNs650 := by
    intro i i' hii'
    apply IntermediateField.adjoin.mono
    rintro z (hz | ⟨j, hj, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨j, lt_of_lt_of_le hj hii', hz⟩
  obtain ⟨j, hj, h_step_hyp_32⟩ := finrank_exists_of_mono_lem MatrixLinearNs650 hmono (L + 1)
  rw [hd] at hj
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
  have h_mem_hyp_3388 : b' ∈ K := IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_insert_of_mem _ rfl))
  let h_mvpoly_poly_hyp_122 : K := ⟨a', h_mem_hyp_2090⟩
  let wittSumDef_2 : K := ⟨b', h_mem_hyp_3388⟩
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
  set H := logHeightFinrankDef_6 a b (P (idx 0)).1 with h_step_hyp_14890
  have h_step_hyp_24908 : logHeightFinrankDef_6 a b (P ⟨0, hn⟩).1 ≤ H := h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx])
  have h_le_hyp_2096 : ∀ k, H ≤ logHeightFinrankDef_6 a b (P (idx k)).1 := fun k => h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx])
  have cardSumDef_10 : ∀ z : K, ht z = ht (z : F) := fun z => (facts.2.2 K F (algebraMap K F) z).symm
  have hab : ht h_mvpoly_poly_hyp_122 + ht wittSumDef_2 ≤ (CoreArithmeticNs812 + CoreArithmeticNs812 ^ 2) * (1 + H) := by
    rw [cardSumDef_10, cardSumDef_10]
    have := h_step_hyp_7706 H h_step_hyp_24908
    nlinarith [sq_nonneg CoreArithmeticNs812, log_height_le_lem_50 (F := F) a', (hh F a b _ _ (h_eq_hyp_7744 (idx 0)) hΔ).1]
  have h_ne_zero_hyp_1428 : 4 * h_mvpoly_poly_hyp_122 ^ 3 + 27 * wittSumDef_2 ^ 2 ≠ 0 := by
    intro h
    apply h_ne_zero_hyp_1698
    have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
      map_ofNat (algebraMap K F) m
    have h' := congrArg (fun z : K => (z : F)) h
    push_cast at h'
    rw [hnum, hnum] at h'
    exact h'
  have key := hL K h_mvpoly_poly_hyp_122 wittSumDef_2 (((↑) : K → F) ⁻¹' S i₀) (Set.range pt) H
    (hd ▸ Submodule.finrank_le K.toSubalgebra.toSubmodule) h_ne_zero_hyp_1428 (artin_galois_eq_lem_1584 (S i₀))
    (hh F a b _ _ (h_eq_hyp_7744 (idx 0)) hΔ).1 ?_ hab ?_
  · rw [hinj.encard_range] at key
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at key
    norm_cast at key
    omega
  ·
    intro z hz
    rw [cardSumDef_10]
    rcases hz with hz | ⟨i, hi, hz | hz⟩
    · have hm := h_step_hyp_7706 H h_step_hyp_24908
      have h_ne_zero_hyp_280 := (hh F a b _ _ (h_eq_hyp_7744 (idx 0)) hΔ).1
      rcases hz with hz | hz <;> rw [hz] <;>
        nlinarith [sq_nonneg CoreArithmeticNs812, log_height_le_lem_50 a', log_height_le_lem_50 b']
    · have hq := h_step_hyp_28530 i H h_step_hyp_24908 (h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [log_height_le_lem_50 (Q i).2]
    · have hq := h_step_hyp_28530 i H h_step_hyp_24908 (h_abs_le_hyp_186 _ _ (by simp [Fin.le_def, idx]; omega))
      rw [hz]
      linarith [log_height_le_lem_50 (Q i).1]
  ·
    rintro _ ⟨k, rfl⟩
    have h_step_hyp_32274 : (pt k).2 ^ 2 = (pt k).1 ^ 3 + h_mvpoly_poly_hyp_122 * (pt k).1 + wittSumDef_2 := by
      apply Subtype.ext
      simpa [pt, h_mvpoly_poly_hyp_122, wittSumDef_2] using h_step_hyp_59266 (idx k)
    refine ⟨h_step_hyp_32274, ?_, fun w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb h_step_hyp_5452 => ?_⟩
    · have hw := (hh K h_mvpoly_poly_hyp_122 wittSumDef_2 _ _ h_step_hyp_32274 h_ne_zero_hyp_1428).2.2.2.2 F (algebraMap K F)
      rw [← hw]
      change H ≤ logHeightFinrankDef_6 a' b' (Q (idx k)).1
      rw [h_mem_hyp_2872]
      exact h_le_hyp_2096 k
    · exact artin_galois_le_of_fin_place_lem_10 K (hs _ (hPs (idx k))).1.2 (a' := h_mvpoly_poly_hyp_122) (b' := wittSumDef_2) (x' := (pt k).1)
        rfl rfl (by simp) rfl w core_arithmetic_eq_lem_23628 h_step_hyp_22396 ha hb h_step_hyp_5452

theorem artin_galois_eq_lem_4320 : IsWittSubspaceEqPred274 := by
  intro matrixDef_584 facts sum d c hc
  obtain ⟨L, hL⟩ := card_eq_zero_lem_34 matrixDef_584 facts sum d c hc
  refine ⟨d * (L + 1) + 5, fun F _ _ hd a b hΔ => ?_⟩
  have hsub : absDef_568 a b (c : F) ⊆ {p ∈ absDef_568 a b (c : F) | p.1 * p.2 ≠ 0} ∪
      {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0} := by
    intro p hp
    by_cases h : p.1 * p.2 = 0
    · exact Or.inr ⟨hp.1, h⟩
    · exact Or.inl ⟨hp, h⟩
  have h_eq_hyp_1326 : {p ∈ absDef_568 a b (c : F) | p.1 * p.2 ≠ 0}.encard ≤ (d * (L + 1) : ℕ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard := hL F hd a b hΔ htf.toFinset (fun p hp => primeSpectrumIdealPrimeDef ((Set.Finite.mem_toFinset htf).mp hp))
    have he : t.encard = (htf.toFinset.card : ℕ∞) := htf.encard_eq_coe_toFinset_card
    rw [htc] at he
    norm_cast at he
    omega
  calc (absDef_568 a b (c : F)).encard
      ≤ ({p ∈ absDef_568 a b (c : F) | p.1 * p.2 ≠ 0} ∪
          {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ p.1 * p.2 = 0}).encard := Set.encard_mono hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (d * (L + 1) : ℕ) + 5 := add_le_add h_eq_hyp_1326 (ncard_abs_eq_zero_lem_14 a b)
    _ = ((d * (L + 1) + 5 : ℕ) : ℕ∞) := by push_cast; ring

end Corollaries.Integral
