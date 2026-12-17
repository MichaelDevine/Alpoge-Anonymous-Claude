module

public import Proofs.Measure.MeasureGaloisNumberField34
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Combinatorics.Pigeonhole
public import Proofs.NumberField.NumberFieldIdealPrimeMem2
public import Proofs.General.AuxLeLemmas165
public import Proofs.Topology.EventuallyFilterLogLe10

@[expose] public section

namespace aux_sym_9833

open Filter NumberField AuxNs397


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def finrankIdealRingHomDef (m₀ : ℕ) (C ζ : ℝ) (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
    (𝔓 : ℕ → Ideal (𝓞 L)) : Prop :=
  𝔞.IsPrime ∧ Ideal.absNorm 𝔞 = Y ∧ Y ∈ primeDef_167 L ∧
    (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ C * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ C * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L)) ∧
    ∀ P ∈ S, P ∈ primeDef_167 L ∧ Y < P ∧ (P : ℝ) ≤ Y * (1 + ζ) ∧
      𝔓 P ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ H ∉ 𝔓 P ∧
      ∃ w : 𝓞 L, house (w : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ∧
        H + (m₀ : 𝓞 L) * w ∈ 𝔓 P ∧ H + (m₀ : 𝓞 L) * w ∉ 𝔓 P ^ 2

theorem finrank_ideal_le_lem_8 {A : ℝ} (hA : 0 < A) :
    ∃ (B C : ℝ) (m₀ : ℕ), 0 < C ∧ 0 < m₀ ∧ ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 → ∃ (Y : ℕ) (S : Finset ℕ) (𝔞 : Ideal (𝓞 L)) (H : 𝓞 L)
        (𝔓 : ℕ → Ideal (𝓞 L)), x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ m₀ < Y ∧
          finrankIdealRingHomDef L m₀ C ζ Y S 𝔞 H 𝔓 ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ∑ P ∈ S, Real.log P := by
  classical
  set d := Module.finrank ℚ L with h_step_42880
  have hd : 0 < d := Module.finrank_pos
  obtain ⟨cg, aux_sym_2711, hcg, h_step_21196, hgen⟩ := finrank_ideal_le_of_galois_lem_4 L
  set m₀ : ℕ := Nat.factorial ⌈aux_sym_2711⌉₊ with hm₀
  have hm : 0 < m₀ := Nat.factorial_pos _
  have hm' : (0 : ℝ) < m₀ := by exact_mod_cast hm
  choose! h_step_8602 h_step_20700 h_step_18135 h_step_41060 using hgen
  have aux_sym_8036 : Ideal.span {(m₀ : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hm.ne'
  haveI : Finite (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Ideal.finiteQuotientOfFreeOfNeBot _ aux_sym_8036
  letI : Fintype (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) := Fintype.ofFinite _
  set q : ℕ := Fintype.card (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) with hq
  have aux_sym_2439 : 0 < q := Fintype.card_pos
  set K : ℝ := q * (3 * (8 * aux_sym_2711 / m₀ + 3) ^ d) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨B, c, hc, h_step_3053⟩ := eventually_filter_le_lem_44 L hA
  set C : ℝ := max (max (4 * K / c) (1 / cg)) aux_sym_2711 with hC
  have aux_sym_8179 : 4 * K / c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h_step_4621 : 1 / cg ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_step_27643 : aux_sym_2711 ≤ C := le_max_right _ _
  have aux_sym_9176 : 0 < C := lt_of_lt_of_le h_step_21196 h_step_27643
  refine ⟨B + 1, C, m₀, aux_sym_9176, hm, ?_⟩
  filter_upwards [h_step_3053, eventually_filter_le_lem_36 hA (by positivity : (0 : ℝ) < c / (2 * K)) hd,
    eventually_ge_atTop 2, (tendsto_rpow_atTop hA).eventually_gt_atTop (m₀ : ℝ)]
    with x hx aux_sym_5417 hx2 hxm
  intro ζ hζ hζ1
  obtain ⟨Y₀, h_step_40734, h_step_1196, hsum⟩ := hx
  have hx0 : 0 < x := by linarith
  have aux_sym_4691 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ
  have h_step_13468 : 0 < Y₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_step_40734
  set s : ℝ := m₀ * ζ * Y₀ ^ ((1 : ℝ) / d) / 2 with hs
  have hs0 : 0 < s := by positivity
  set N : ℕ := ⌈aux_sym_2711 * (2 * Y₀) ^ ((1 : ℝ) / d) / s⌉₊ with hN
  set T : Finset ℕ := (Finset.Icc ⌈Y₀⌉₊ ⌊2 * Y₀⌋₊).filter (· ∈ primeDef_167 L) with hT
  have hTm : ∀ P ∈ T, P ∈ primeDef_167 L ∧ Y₀ ≤ P ∧ (P : ℝ) ≤ 2 * Y₀ := by
    intro P hP
    rw [hT, Finset.mem_filter, Finset.mem_Icc] at hP
    exact ⟨hP.2, Nat.ceil_le.mp hP.1.1, (Nat.le_floor_iff (by positivity)).mp hP.1.2⟩
  set key : ℕ → (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)}) × (InfinitePlace L → ℤ × ℤ) × ℕ := fun P =>
    (Ideal.Quotient.mk _ (h_step_18135 P), placeDef_27 s ((h_step_18135 P : 𝓞 L) : L), ⌊(P : ℝ) / (ζ * Y₀)⌋₊) with h_step_2030
  set keys := (Finset.univ : Finset (𝓞 L ⧸ Ideal.span {(m₀ : 𝓞 L)})) ×ˢ
    (auxDef_1928 (K := L) N ×ˢ Finset.range (⌊2 / ζ⌋₊ + 1)) with h_step_47038
  have hmaps : ∀ P ∈ T, key P ∈ keys := by
    intro P hP
    obtain ⟨hPs, -, hP2⟩ := hTm P hP
    have h_step_12339 := h_step_41060 P hPs
    have hh : house ((h_step_18135 P : 𝓞 L) : L) ≤ aux_sym_2711 * (2 * Y₀) ^ ((1 : ℝ) / d) := by
      rw [aux_sym_9833.ring_hom_complex_iff_lem_10 (by positivity)]
      intro σ
      refine (h_step_12339.2.2.2.2.2 σ).2.trans ?_
      gcongr
    have aux_sym_903 := aux_mem_lem_2631 (R := aux_sym_2711 * (2 * Y₀) ^ ((1 : ℝ) / d)) hs0 hh
    rw [h_step_47038, h_step_2030]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨aux_sym_903, ?_⟩
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    rw [div_le_div_iff₀ (by positivity) aux_sym_4691]
    nlinarith
  have hcard : (keys.card : ℝ) ≤ K / ζ ^ (d + 1) := by
    have h1 : keys.card = q * ((2 * N + 1) ^ d * (⌊2 / ζ⌋₊ + 1)) := by
      rw [h_step_47038, Finset.card_product, Finset.card_product, Finset.card_univ, finrank_card_eq_lem_9,
        Finset.card_range]
    rw [h1, Nat.cast_mul, hK, mul_div_assoc]
    gcongr
    exact aux_le_lem_3824 hd hm h_step_21196.le aux_sym_4691 hζ1 h_step_13468
  set b : ℝ := c * Y₀ * ζ ^ (d + 1) / K with hb
  have aux_sym_989 : 0 < b := by rw [hb]; positivity
  have h_step_9666 : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    linarith [mul_pos hc h_step_13468]
  have h_step_26346 : keys.card • b ≤ ∑ P ∈ T, Real.log P := by
    rw [nsmul_eq_mul]
    calc (keys.card : ℝ) * b ≤ K / ζ ^ (d + 1) * b := by gcongr
      _ = c * Y₀ := by
        rw [hb]
        field_simp
      _ ≤ _ := hsum
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps
    ⟨_, hmaps _ h_step_9666.choose_spec⟩ h_step_26346
  set F := T.filter (fun P => key P = y) with hF
  have h_step_52576 : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hy
    linarith
  set Y := F.min' h_step_52576 with h_step_47949
  have h_step_52333 : Y ∈ F := F.min'_mem h_step_52576
  have h_step_27748 : Y ∈ T := (Finset.mem_filter.mp h_step_52333).1
  have h_step_51685 : key Y = y := (Finset.mem_filter.mp h_step_52333).2
  obtain ⟨h_step_28320, h_step_18560, h_step_33477⟩ := hTm Y h_step_27748
  obtain ⟨h_step_11707, h_step_55190, h_step_48316, -, h_step_20515, h_step_53145⟩ := h_step_41060 Y h_step_28320
  have aux_sym_5173 : Y.Prime := h_step_28320.1
  have h_step_40907 : x ^ A ≤ Y := h_step_40734.trans h_step_18560
  have h_step_50965 : m₀ < Y := by exact_mod_cast hxm.trans_le h_step_40907
  refine ⟨Y, F.erase Y, h_step_8602 Y, h_step_18135 Y, h_step_8602, h_step_40907, ?_, h_step_50965,
    ⟨h_step_11707.1, h_step_55190, h_step_28320, mem_of_ideal_lem_50 h_step_48316 h_step_20515, ?_, ?_⟩, ?_⟩
  · have hxB := Real.rpow_nonneg hx0.le B
    calc (Y : ℝ) ≤ 2 * Y₀ := h_step_33477
      _ ≤ x * x ^ B := by nlinarith
      _ = x ^ (B + 1) := by rw [Real.rpow_add_one hx0.ne', mul_comm]
  · intro φ
    obtain ⟨h1, h2⟩ := h_step_53145 φ
    constructor
    · calc (Y : ℝ) ^ ((1 : ℝ) / d) = 1 / cg * (cg * (Y : ℝ) ^ ((1 : ℝ) / d)) := by
            rw [← mul_assoc, one_div_mul_cancel hcg.ne', one_mul]
        _ ≤ C * ‖φ (h_step_18135 Y : L)‖ := mul_le_mul h_step_4621 h1 (by positivity) aux_sym_9176.le
    · exact h2.trans (mul_le_mul_of_nonneg_right h_step_27643 (by positivity))
  · intro P hP
    rw [Finset.mem_erase] at hP
    obtain ⟨h_step_43370, h_step_50015⟩ := hP
    have h_step_44540 : P ∈ T := (Finset.mem_filter.mp h_step_50015).1
    have aux_sym_10693 : key P = y := (Finset.mem_filter.mp h_step_50015).2
    obtain ⟨hPs, h_step_44725, hP2⟩ := hTm P h_step_44540
    obtain ⟨h_step_23534, h_step_38524, h_step_33048, -, h_step_33081, -⟩ := h_step_41060 P hPs
    have hPp : P.Prime := hPs.1
    have h_step_28053 : Y < P := lt_of_le_of_ne (F.min'_le P h_step_50015) (Ne.symm h_step_43370)
    have h_step_44034 : m₀ < P := h_step_50965.trans h_step_28053
    have h_step_3248 := aux_sym_10693.trans h_step_51685.symm
    simp only [h_step_2030, Prod.mk.injEq] at h_step_3248
    obtain ⟨aux_sym_1386, aux_sym_5010, hq3⟩ := h_step_3248
    refine ⟨hPs, h_step_28053, ?_, h_step_23534,
      of_ideal_prime_lem_12 hPp aux_sym_5173 hm h_step_44034 h_step_43370 h_step_23534 h_step_38524 h_step_11707.1 h_step_55190 h_step_48316 h_step_20515, ?_⟩
    · have h_step_33801 : 0 < ζ * Y₀ := by positivity
      have e1 : (P : ℝ) / (ζ * Y₀)     < ⌊(P : ℝ) / (ζ * Y₀)⌋₊ + 1 := Nat.lt_floor_add_one _
      have e2 : (⌊(Y : ℝ) / (ζ * Y₀)⌋₊ : ℝ) ≤ (Y : ℝ) / (ζ * Y₀) := Nat.floor_le (by positivity)
      rw [hq3] at e1
      have aux_sym_7858 : (P : ℝ) / (ζ * Y₀) < (Y : ℝ) / (ζ * Y₀) + 1 := by linarith
      rw [div_lt_iff₀ h_step_33801, add_mul, div_mul_cancel₀ _ h_step_33801.ne', one_mul] at aux_sym_7858
      nlinarith
    · have hh : house (((h_step_18135 P - h_step_18135 Y : 𝓞 L)) : L) ≤ m₀ * (ζ * Y₀ ^ ((1 : ℝ) / d)) := by
        have h3 := aux_le_lem_2783 hs0 aux_sym_5010
        push_cast
        calc _ ≤ 2 * s := h3
          _ = _ := by rw [hs]; ring
      obtain ⟨w, hw, h_step_16362⟩ := le_of_ideal_lem_55 hm aux_sym_1386 hh
      refine ⟨w, h_step_16362.trans ?_, ?_, ?_⟩
      · gcongr
      · rw [← hw]
        exact mem_of_ideal_lem_42 h_step_33048
      · rw [← hw]
        exact of_ideal_prime_lem_11 hPp hm h_step_44034 h_step_23534 h_step_33048 h_step_33081
  · have hsplit : ∑ P ∈ F.erase Y, Real.log P + Real.log Y = ∑ P ∈ F, Real.log P :=
      Finset.sum_erase_add _ _ h_step_52333
    have h_step_5984 : Real.log Y ≤ Real.log (2 * Y₀) :=
      Real.log_le_log (by exact_mod_cast aux_sym_5173.pos) h_step_33477
    have hl := aux_sym_5417 Y₀ ζ h_step_40734 hζ
    have hmid : c / (2 * K) * Y₀ * ζ ^ (d + 1) = b / 2 := by
      rw [hb]
      field_simp
    have hlhs : ζ ^ (d + 1) * Y / C ≤ b / 2 := by
      rw [div_le_iff₀ aux_sym_9176]
      calc ζ ^ (d + 1) * Y ≤ ζ ^ (d + 1) * (2 * Y₀) := by gcongr
        _ = b / 2 * (4 * K / c) := by
          rw [hb]
          field_simp
          ring
        _ ≤ b / 2 * C := mul_le_mul_of_nonneg_left aux_sym_8179 (by linarith)
    linarith

end aux_sym_9833
