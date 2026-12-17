module

public import Proofs.Galois.GaloisNumberFieldDistMem
public import Proofs.Galois.GaloisNumberFieldDistLe17
public import Proofs.Galois.GaloisNumberFieldLogLe2
public import Proofs.Galois.GaloisNumberFieldNnrealMem
public import Proofs.Galois.GaloisNumberFieldNnrealLe10
public import Proofs.Galois.GaloisNumberFieldLogLe8
public import Proofs.General.ExpLogSqrtLe2
public import Proofs.General.AuxLemmas1439
public import Proofs.Finset.ExpLogFinsetLe23
public import Proofs.Measure.MeasureIntegrableGalois

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_21050 : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 →
    ∀ (p : aux_sym_360 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, aux_sym_2804 (aux_sym_10645 (ℓ i).1) ≤ o ∧ aux_sym_2804 (aux_sym_10645 (ℓ i).2) ≤ o) →
      (∀ i, aux_sym_2804 (ℓ i).1 ≤ ρ / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → aux_sym_9065 ≤ Real.exp E →
      ∃ U : AuxStruct10 h p ℓ A ρ o, U.s.aux_sym_272 ≤ Real.exp (E ^ c₀ * c₀) ∧ U.AuxNs377 (c₀ * aux_sym_9065 * ρ ^ 2 * o) := by
  classical
  obtain ⟨aux_sym_2246, aux_sym_2752, hbc⟩ := AuxNs5669.log_le_lem_876 (L := L)
  obtain ⟨c, hc, h_step_40890⟩ := AuxNs5669.aux_le_lem_2665 152 (10 ^ 30 * aux_sym_2246) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h aux_sym_9065 m0 hL p ι _ ℓ A R B ρ o E hA hρ ho h_step_15911 aux_sym_8683 hpr hℓ hE hι hR hB h_step_6701 h_step_28124 h_step_29386 h_step_23222
  obtain ⟨K, hK, h_step_5448⟩ := h_step_40890 E hE
  set G : ℝ := Real.exp E with h_step_15761
  have aux_sym_7004 : 7 ≤ G := AuxNs5669.exp_le_lem_171 hE
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : 1 ≤ G := by linarith
  have aux_sym_10160 : 100 ≤ aux_sym_9065 := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_step_37721 : G⁻¹ ≤ o := (inv_le_comm₀ ho h_step_41509).mp h_step_29386
  have h_step_18911 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have h_step_2462 : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ aux_sym_4939; linarith
  set aux_sym_8736 : ℝ := 2 * K * r' with h_step_9496
  set h_step_52365 : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.logCardDef_9 p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_step_8066 : 0 ≤ aux_sym_8736 := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * aux_sym_8736 := le_add_of_nonneg_right (mul_nonneg hw0 h_step_8066)
  set δ : ℝ := h_step_52365 / (1 + w * aux_sym_8736) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have h_step_26062 : 0 < h_step_52365 := inv_pos.mpr (mul_pos (by positivity) (pow_pos h_step_41509 80))
  have h_step_4630 : 0 < δ := div_pos h_step_26062 (by linarith)
  have h_step_33884 : δ ≤ h_step_52365 := div_le_self h_step_26062.le hden
  obtain ⟨h_step_18868, h_step_24181, h_step_41736, h_step_19304, h_step_50995, -⟩ :=
    AuxNs5669.aux_lem_33320 (K := K) aux_sym_7004 hA' h_step_6701 hδ1 h_step_4630.le h_step_33884 hκ
  have h_step_13172 : δ ≤ o := h_step_33884.trans (h_step_19304.trans h_step_37721)
  have h_step_48259 : δ ≤ 1 := h_step_33884.trans h_step_50995
  set R₁ : ℝ := max R 1 with h_step_44934
  set aux_sym_10112 : ℝ := max B 0 with h_step_44554
  set R' : ℝ := aux_sym_9065 * R₁ with h_step_37750
  set h_step_14586 : ℝ := aux_sym_10112 + R' * Real.log (2 * R' * (1 + w * aux_sym_8736) / h_step_52365) with h_step_4549
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have h_step_46413 : 0 ≤ Real.log (2 * R' * (1 + w * aux_sym_8736) / h_step_52365) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_26062]
    have h2 : 1 ≤ 2 * R' * (1 + w * aux_sym_8736) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have h_step_258 : 0 ≤ h_step_14586 := by
    have : 0 ≤ aux_sym_10112 := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) h_step_46413)
  obtain ⟨aux_sym_3989, I₀, θ, h_step_54337, h_step_170, h_step_235, aux_sym_9871⟩ : ∃ (aux_sym_3989 : ι → h.W.M.F × h.W.M.F) (I₀ : Finset aux_sym_247) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * aux_sym_9065 * o ∧ ∀ i,
        (AuxNs6681 I₀ (aux_sym_3989 i).1 ∧ AuxNs6681 I₀ (aux_sym_3989 i).2) ∧
        (h.IsRat (aux_sym_3989 i).1 R' h_step_14586 ∧ h.IsRat (aux_sym_3989 i).2 R' h_step_14586) ∧
        (o + dist (aux_sym_3989 i).1 (ℓ i).1 ≤ θ ∧ o + dist (aux_sym_3989 i).2 (ℓ i).2 ≤ θ) ∧
        (aux_sym_2804 (aux_sym_3989 i).1 ≤ ρ ∧ aux_sym_2804 (aux_sym_3989 i).2 ≤ ρ) ∧
        (aux_sym_2804 (aux_sym_10645 (aux_sym_3989 i).1) ≤ δ ∧ aux_sym_2804 (aux_sym_10645 (aux_sym_3989 i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, aux_sym_2804 x ≤ dist x y + aux_sym_2804 y := fun x y => dist_triangle x y 0
    have aux_sym_8282 : 100 * o ≤ aux_sym_9065 * o := mul_le_mul_of_nonneg_right aux_sym_10160 ho.le
    by_cases h_step_52168 : 2 * (aux_sym_9065 + 2) * o ≤ ρ
    · obtain ⟨aux_sym_3989, I₀, hrec⟩ := dist_log_le_lem_44 hL ℓ (R := R₁) (B := aux_sym_10112) (o := o) hR₁ h_step_4630 h_step_48259
        (fun i => ⟨(aux_sym_8683 i).1.mono (le_max_left _ _) (le_max_left _ _),
          (aux_sym_8683 i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have aux_sym_5417 : aux_sym_9065 * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * aux_sym_8736) / h_step_52365) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) h_step_4630)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ h_step_26062.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨aux_sym_3989, I₀, (aux_sym_9065 + 2) * o, mul_pos (by linarith only [aux_sym_10160]) ho, by linarith only [h_step_52168, aux_sym_8282, ho],
        by linarith only [aux_sym_8282, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, aux_sym_4352⟩, ⟨aux_sym_1538, aux_sym_5488⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : aux_sym_10112 + aux_sym_9065 * R₁ * Real.log (2 * R₁ / δ) ≤ h_step_14586 := by rw [h_step_4549]; linarith only [aux_sym_5417]
      have h_step_10213 : aux_sym_9065 * R₁ ≤ R' := le_of_eq h_step_37750.symm
      refine ⟨hlv, ⟨hr1.mono h_step_10213 hB1, aux_sym_4352.mono h_step_10213 hB1⟩,
        ⟨by linarith only [aux_sym_1538, h_step_13172], by linarith only [aux_sym_5488, h_step_13172]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (aux_sym_3989 i).1 (ℓ i).1
        linarith only [this, aux_sym_1538, (hℓ i).1, h_step_13172, h_step_52168, ho, aux_sym_8282]
      · have := hn (aux_sym_3989 i).2 (ℓ i).2
        linarith only [this, aux_sym_5488, (hℓ i).2, h_step_13172, h_step_52168, ho, aux_sym_8282]
    · push_neg at h_step_52168
      have h0 : h.IsRat (0 : h.W.M.F) R' h_step_14586 := Ext.IsRat.aux_sym_256.mono (by linarith only [hR']) h_step_258
      have h_step_17229 : AuxNs6681 (∅ : Finset aux_sym_247) (0 : h.W.M.F) := fun g _ _ _ => h.W.aux_sym_4690 g
      have h_step_21009 : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [h_step_18911, hρ]
        linarith only [this, h_step_15911]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [h_step_21009],
        by linarith only [h_step_52168, aux_sym_8282, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = aux_sym_2804 y := fun y => dist_comm 0 y
      refine ⟨⟨h_step_17229, h_step_17229⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [aux_eq_zero_lem_2150]; linarith only [hρ]
      · simp only [aux_eq_zero_lem_2150]; linarith only [hρ]
      · rw [AuxNs5669.aux_eq_zero_lem_1237]; exact h_step_4630.le
      · rw [AuxNs5669.aux_eq_zero_lem_1237]; exact h_step_4630.le
  have h_step_39804 := fun i => (aux_sym_9871 i).1
  have aux_sym_1417 := fun i => (aux_sym_9871 i).2.1
  have h_step_42453 := fun i => (aux_sym_9871 i).2.2.1
  have hnm := fun i => (aux_sym_9871 i).2.2.2.1
  have hp0 := fun i => (aux_sym_9871 i).2.2.2.2
  set φ := (auxDef_8594 h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (auxDef_8594 h.toExt).spec I₀
  have hφ1 : ∀ i, φ (aux_sym_3989 i).1 = g • (aux_sym_3989 i).1 := fun i => hg _ (h_step_39804 i).1
  have hφ2 : ∀ i, φ (aux_sym_3989 i).2 = g • (aux_sym_3989 i).2 := fun i => hg _ (h_step_39804 i).2
  have hgn : ∀ x : h.W.M.F, aux_sym_2804 (g • x) = aux_sym_2804 x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.aux_sym_4690 g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, auxDef_1821 (φ (aux_sym_3989 i).1) := fun i => by rw [hφ1]; exact ((aux_sym_1417 i).1.aux_sym_192 g).mean
  have aux_sym_514 : ∀ i, auxDef_1821 (φ (aux_sym_3989 i).2) := fun i => by rw [hφ2]; exact ((aux_sym_1417 i).2.aux_sym_192 g).mean
  have hn1 : ∀ i, aux_sym_2804 (φ (aux_sym_3989 i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, aux_sym_2804 (φ (aux_sym_3989 i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, auxDef_9217 (A • φ (aux_sym_3989 i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((aux_sym_1417 i).2.aux_sym_192 g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (aux_sym_3989 i).1) ∪
    (Finset.univ.image fun i => A • φ (aux_sym_3989 i).2) ∪ {0} with h_step_47949
  set aux_sym_7730 : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (aux_sym_3989 i).1, A • φ (aux_sym_3989 i).2)) ∪
      (Finset.univ.image fun i => (φ (aux_sym_3989 i).1, (0 : h.W.M.F))) with h_step_9827
  have h_step_39665 : ∀ y ∈ Y, (∃ i, y = φ (aux_sym_3989 i).1) ∨ (∃ i, y = A • φ (aux_sym_3989 i).2) ∨ y = 0 := by
    intro y hy
    rw [h_step_47949] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have h_step_12561 : ∀ q ∈ aux_sym_7730, ∃ i, q = (φ (aux_sym_3989 i).1, A • φ (aux_sym_3989 i).2) ∨ q = (φ (aux_sym_3989 i).1, 0) := by
    intro q hq
    rw [h_step_9827] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have h_step_40752 : ∀ i, φ (aux_sym_3989 i).1 ∈ Y := fun i => by
    rw [h_step_47949]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (aux_sym_3989 i).1) (Finset.mem_univ i)))
  have h_step_33477 : ∀ i, A • φ (aux_sym_3989 i).2 ∈ Y := fun i => by
    rw [h_step_47949]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (aux_sym_3989 i).2) (Finset.mem_univ i)))
  have h_step_33655 : (0 : h.W.M.F) ∈ Y := by
    rw [h_step_47949]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (aux_sym_3989 i).1, A • φ (aux_sym_3989 i).2) ∈ aux_sym_7730 := fun i => by
    rw [h_step_9827]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (aux_sym_3989 i).1, A • φ (aux_sym_3989 i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (aux_sym_3989 i).1, (0 : h.W.M.F)) ∈ aux_sym_7730 := fun i => by
    rw [h_step_9827]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (aux_sym_3989 i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have h_step_43800 : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [h_step_47949]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, aux_sym_4939]
  have hPc : (aux_sym_7730.card : ℝ) ≤ 4 * G := by
    have h1 : aux_sym_7730.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [h_step_9827]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (aux_sym_7730.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, aux_sym_4939]
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_32906 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul h_step_6701 h_step_28124 (by linarith only [hρ]) h_step_41509.le
  have h_step_42485 : aux_sym_688 Y aux_sym_7730 (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases h_step_39665 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, h_step_28124, h_step_35702, h_step_41509]⟩
      · refine ⟨AuxNs6320.of_nnreal_lem_359 (aux_sym_514 i) A, ?_⟩
        rw [aux_eq_lem_14871]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, h_step_32906, h_step_35702, h_step_41509]
      · exact ⟨aux_sym_6440.aux_sym_8397, by rw [aux_eq_zero_lem_2150]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := h_step_12561 q hq
      · exact ⟨h_step_40752 i, h_step_33477 i, hb2 i⟩
      · exact ⟨h_step_40752 i, h_step_33655, ⟨0, (Ext.IsRat.aux_sym_256 (h := h.toExt)).range⟩⟩
  have hadm : finsetDef_281 Y r' κ (finsetDef_49 h.toExt r') := by
    intro z hz
    obtain ⟨aux_sym_1439, hzb, h_step_45960, J, aux_sym_5952, hzJ⟩ := hz
    refine ⟨aux_sym_1439, hzb, h_step_45960, fun y hy => ?_⟩
    have h_step_18726 : 0 ≤ aux_sym_2804 z := aux_sym_6881 z
    have hip : ∀ x : h.W.M.F, AuxNs6681 I₀ x → aux_sym_2804 (aux_sym_10645 x) ≤ δ → |aux_sym_6129 (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (AuxNs5669.le_of_finset_lem_82 h.toExt hx aux_sym_5952 hzJ).trans
        (mul_le_mul hpx h_step_45960 h_step_18726 h_step_4630.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h_step_4630.le (by linarith only [h_step_2462])) hA'
    rcases h_step_39665 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (h_step_39804 i).1 (hp0 i).1).trans hκ'
    · rw [aux_sym_1725, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (h_step_39804 i).2 (hp0 i).2) A.coe_nonneg
    · rw [aux_eq_zero_lem_1076, abs_zero]; exact h_step_18868
  set H₀ : ℝ := 10 ^ 4 * aux_sym_2246 * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_step_265
  set H : ℝ := 10 ^ 4 * aux_sym_2246 * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_step_41540
  have aux_sym_9176 : 0 ≤ 10 ^ 4 * aux_sym_2246 := mul_nonneg (by norm_num) (by linarith only [aux_sym_2752])
  have h_step_18777 : 0 ≤ H₀ := mul_nonneg (mul_nonneg aux_sym_9176 (pow_nonneg h_step_41509.le 6)) (sq_nonneg _)
  have h_step_9444 : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_4939 (by norm_num)) aux_sym_9176)
      (sq_nonneg _)
  have h_step_8519 : 0 ≤ H := h_step_18777.trans h_step_9444
  have h_step_10372 : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [h_step_265, h_step_41540]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right h_step_6701 h_step_18777
  have h_step_4626 : R' ≤ G ^ 2 := by
    rw [h_step_37750, pow_two]; exact mul_le_mul h_step_23222 (max_le hR aux_sym_4939) (by linarith only [hR₁]) h_step_41509.le
  have h_step_13193 : (0 : ℝ) ≤ aux_sym_10112 := le_max_right B 0
  have h_step_27484 : aux_sym_10112 ≤ G := max_le hB h_step_41509.le
  have h_step_9225 : ∀ s : AuxNs343 h p, s.aux_sym_272 ≤ aux_sym_8736 → ∀ x : h.W.M.F, h.IsRat x R' h_step_14586 → aux_sym_2804 (aux_sym_10645 x) ≤ δ →
      (h.aux_sym_195 p).b (φ x) s.aux_sym_283 ≤ H₀ := by
    intro s hs x hx hpx
    have h_step_1773 : aux_sym_2804 (aux_sym_10645 x) * (1 + w * aux_sym_8736) ≤ h_step_52365 := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h aux_sym_9065 m0 hL p s x R' aux_sym_10112 aux_sym_8736 h_step_52365 hR' h_step_26062 h_step_50995 hs hx h_step_1773
    rw [max_eq_left h_step_13193] at h1
    exact h1.trans (AuxNs5669.log_le_of_exp_lem_13 h_step_15761.symm hE aux_sym_2752 (by linarith only [aux_sym_10160]) h_step_23222 hR' h_step_4626 h_step_13193 h_step_27484)
  have h_step_23892 : 0 ≤ r' := by linarith only [h_step_2462]
  have hbound : ∀ n ∈ (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_427 (finsetDef_49 h.toExt r') AuxNs423.o (2 * K),
      ∀ y ∈ Y, (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, aux_sym_8119, -⟩ := AuxNs343.le_of_finset_lem_18 h_step_23892 (fun z hz => hz) hn
    subst hsn
    have hsL : s.aux_sym_272 ≤ aux_sym_8736 := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at aux_sym_8119; exact aux_sym_8119
    have hvol : s.aux_sym_283 ∈ auxDef_1845 (h.aux_sym_7739 p) := s.aux_lem_10371.1
    show (h.aux_sym_7739 p).aux_sym_195.b y s.aux_sym_283 ≤ H
    rcases h_step_39665 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (h_step_9225 s hsL _ (aux_sym_1417 i).1 (hp0 i).1).trans h_step_9444
    · rw [eq_of_nnreal_lem_35 hvol A (aux_sym_514 i)]
      exact (mul_le_mul_of_nonneg_left (h_step_9225 s hsL _ (aux_sym_1417 i).2 (hp0 i).2) A.coe_nonneg).trans h_step_10372
    · rw [aux_eq_zero_lem_133 hvol]; exact h_step_8519
  have aux_sym_989 : ∀ y ∈ Y, (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).b y AuxNs423.o = 0 :=
    fun y _ => aux_sym_9762.aux_eq_zero_lem_492 (v := (h.aux_sym_7739 p).aux_sym_195) y
  obtain ⟨h_step_54353, h_step_43314⟩ := AuxNs5669.log_le_lem_572 (K := K) aux_sym_7004 aux_sym_2752 h_step_41540
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_step_54353 h_step_43314 (by norm_num)) (by norm_num)).trans hK
  have hK1 := AuxNs5669.aux_le_lem_3663 h_step_54353 h_step_18868 h_step_24181 hK2
  have aux_sym_7803 : 1 ≤ G ^ 2 := one_le_pow₀ aux_sym_4939
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_step_41509 3))
  have aux_sym_3785 : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) aux_sym_4939
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_step_41509 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := AuxNs6320.mem_of_finset_card_lem_2 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) AuxNs423.o Y aux_sym_7730
    (finsetDef_49 h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    aux_mem_lem_1446 h_step_42485 h_step_43800 hPc hadm hbound aux_sym_989 (by linarith only [aux_sym_4939]) (by linarith only [aux_sym_7803])
    h_step_2462 h_step_8519 hε0 aux_sym_3785 he0 (AuxNs5669.aux_sym_2272 aux_sym_7004) h_step_18868 hK1 hK2
  obtain ⟨s, h_step_15662, -, aux_sym_8119, -⟩ := AuxNs343.le_of_finset_lem_18 h_step_23892 (fun z hz => hz) hΛ
  have hsL : s.aux_sym_272 ≤ aux_sym_8736 := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at aux_sym_8119; exact aux_sym_8119
  have h_step_14488 : ρ + θ ≤ 2 * G := by linarith only [h_step_170, h_step_28124]
  have h_step_48067 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  refine ⟨{
      aux_sym_3989 := aux_sym_3989, I₀ := I₀, aux_sym_1635 := h_step_39804, θ := θ, fld_2680 := h_step_54337, aux_sym_3679 := h_step_42453, norm_le := hnm,
      s := s, Y := Y, aux_sym_7730 := aux_sym_7730, mem := fun i => ⟨h_step_40752 i, h_step_33477 i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, aux_sym_5172 := h_step_42485, adm := hadm,
      aux_sym_940 := by rw [h_step_15662]; exact hst, fld_2906 := h_step_18868, aux_sym_2272 := ?_, aux_sym_2130 := ?_, aux_sym_3801 := ?_,
      aux_sym_10029 := hA, aux_sym_4136 := ?_, one_le := h_step_2462
    }, ?_, ?_⟩
  · refine h_step_41736.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) aux_sym_4939
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos h_step_41509 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left h_step_14488 (pow_nonneg h_step_41509.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_step_41509.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul h_step_6701 h_step_14488 (by linarith only [h_step_54337, hρ]) h_step_41509.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_step_41509.le 7
    rw [hr']; linarith only [h1, h2, h_step_48067, h3]
  · exact AuxNs5669.aux_sym_4947 h_step_15761.symm hE aux_sym_2752 hc (le_max_left _ _) hsL h_step_5448
  · obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := AuxNs5669.aux_lem_26539 (c := max c 300) aux_sym_7004 hA' h_step_6701 hρ h_step_28124 ho h_step_37721 h_step_15911
      aux_sym_10160 h_step_54337 h_step_170 h_step_235 he0.le h_step_18868 h_step_41736 (le_max_right _ _)
    exact ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩

end aux_sym_10207.AuxNs1824
