module
public import Proofs.MvPolynomial.MvpolyPolySubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs6470

theorem aux_lem_322 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : x ≤ 1) (hy1 : y < 1) {α β l m : ℕ} (hlm : l < m) (h : x ^ α * y ^ l = x ^ β * y ^ m) :
    ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ y ^ e = x ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlm
  have h' : x ^ α = x ^ β * y ^ (d + 1) := by
    apply mul_right_cancel₀ (pow_ne_zero l hy)
    rw [h, mul_assoc, ← pow_add]
    congr 2
    omega
  have h_step_33282 : y ^ (d + 1) < 1 := by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hy1.le d)) hy1
  rcases le_or_gt α β with hab | hab
  · exfalso
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : x ^ α * 1 = x ^ α * (x ^ r * y ^ (d + 1)) :=
      calc x ^ α * 1 = x ^ α := mul_one _
        _ = x ^ (α + r) * y ^ (d + 1) := h'
        _ = x ^ α * (x ^ r * y ^ (d + 1)) := by rw [pow_add, mul_assoc]
    have h2 := mul_left_cancel₀ (pow_ne_zero α hx) h1
    exact lt_irrefl (1 : Γ) (h2.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' hx1 r)) h_step_33282))
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    refine ⟨d + 1, r + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero β hx)
    rw [← h', ← pow_add, add_assoc]

end AuxNs6470

theorem AuxNs1778 : AuxNs6470 := by
  intro K _ _ O n h z i a hz hO ha ha0
  classical
  obtain ⟨p, hpa, hpb, hpX⟩ := AuxNs401.aux_lem_28684 i hz ha
  set c : ℕ → K := fun l => aeval z (p.coeff l) with hc
  set D := p.natDegree
  have h_step_27609 : ∀ j, z j ∈ O := hO.1.2
  have hzi : O.valuation (z i) ≠ 0 := O.valuation.ne_zero_iff.2 (hz.ne_zero i)
  have h_step_30375 : O.valuation a ≠ 0 := O.valuation.ne_zero_iff.2 ha0
  have h_step_8070 : ∀ l, p.coeff l ≠ 0 → ∃ α ≤ h, O.valuation (c l) = O.valuation (z i) ^ α := by
    intro l hl
    obtain ⟨α, c', hα, he, hb, hX⟩ := AuxNs401.aux_lem_29165 i hl (hpb l)
    refine ⟨α, hα, ?_⟩
    simp only [hc, he, map_mul, map_pow, aeval_X]
    rw [hO.2.2 c' hb hX, mul_one]
  have hsum : ∑ l ∈ Finset.range (D + 1), c l * a ^ l = 0 := by
    have h1 := hpa
    rw [Polynomial.eval_eq_sum_range' (n := D + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)] at h1
    simpa [Polynomial.coeff_map, hc] using h1
  have hex : ∃ l, p.coeff l ≠ 0 := by
    obtain ⟨l, hl⟩ := hpX
    exact ⟨l, fun h0 => hl (by rw [h0]; exact dvd_zero _)⟩
  set k₀ := Nat.find hex
  have h_step_42268 : p.coeff k₀ ≠ 0 := Nat.find_spec hex
  have h_step_50411 : k₀ ≤ D := Polynomial.le_natDegree_of_ne_zero h_step_42268
  refine ⟨fun h_step_15612 => ?_, fun hav => ?_⟩
  ·
    have hbelow : ∀ l < k₀, c l = 0 := fun l hl => by
      have h0 : p.coeff l = 0 := not_not.mp (Nat.find_min hex hl)
      simp [hc, h0]
    set T := ∑ l ∈ Finset.Ico (k₀ + 1) (D + 1), c l * a ^ (l - (k₀ + 1)) with hT
    have aux_sym_8976 : ∑ l ∈ Finset.range k₀, c l * a ^ l = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hbelow l (Finset.mem_range.1 hl), zero_mul]
    have h_step_33949 : a ^ k₀ * (c k₀ + a * T) = ∑ l ∈ Finset.range (D + 1), c l * a ^ l := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le h_step_50411), aux_sym_8976, zero_add,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : k₀ < D + 1), hT, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_Ico] at hl
        have aux_sym_5406 : a ^ l = a ^ k₀ * a * a ^ (l - (k₀ + 1)) := by
          rw [← pow_succ, ← pow_add, Nat.add_sub_cancel' hl.1]
        rw [aux_sym_5406]
        ring
    obtain ⟨α, c', hα, he, hb', hX'⟩ := AuxNs401.aux_lem_29165 i h_step_42268 (hpb k₀)
    have hu : O.valuation (aeval z c') = 1 := hO.2.2 c' hb' hX'
    have hu0 : aeval z c' ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
    have h_step_54076 : c k₀ = z i ^ α * aeval z c' := by simp only [hc, he, map_mul, map_pow, aeval_X]
    have h_step_14040 : c k₀ = -(a * T) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (h_step_33949.trans hsum)).resolve_left (pow_ne_zero _ ha0))
    have h_step_21574 : T ∈ O :=
      sum_mem fun l _ => mul_mem (AuxNs401.aux_sym_8037 (S := O.toSubring) h_step_27609 (p.coeff l)) (pow_mem h_step_15612 _)
    have h_step_11422 : (aeval z c')⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hα
    have h_step_13591 : z i ^ α = -(a * T) * (aeval z c')⁻¹ := by
      rw [← h_step_14040, h_step_54076, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    have aux_sym_8526 : z i ^ h / a = z i ^ r * (-T * (aeval z c')⁻¹) := by
      rw [div_eq_iff ha0, hr, pow_add, h_step_13591]
      ring
    rw [aux_sym_8526]
    exact mul_mem (pow_mem (h_step_27609 i) _) (mul_mem (neg_mem h_step_21574) h_step_11422)
  ·
    have htv : ∀ l, O.valuation (c l * a ^ l) ≠ 0 →
        ∃ α, O.valuation (c l * a ^ l) = O.valuation (z i) ^ α * O.valuation a ^ l := by
      intro l hl
      have aux_sym_446 : p.coeff l ≠ 0 := fun h0 => hl (by simp [hc, h0])
      obtain ⟨α, -, aux_sym_6589⟩ := h_step_8070 l aux_sym_446
      exact ⟨α, by rw [map_mul, map_pow, aux_sym_6589]⟩
    have hmem : k₀ ∈ Finset.range (D + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le h_step_50411)
    have h_step_40722 : O.valuation (c k₀ * a ^ k₀) ≠ 0 := by
      obtain ⟨α, -, aux_sym_6589⟩ := h_step_8070 k₀ h_step_42268
      rw [map_mul, map_pow, aux_sym_6589]
      exact mul_ne_zero (pow_ne_zero _ hzi) (pow_ne_zero _ h_step_30375)
    obtain ⟨l₁, hl₁, hmax⟩ := Finset.exists_max_image (Finset.range (D + 1))
      (fun l => O.valuation (c l * a ^ l)) ⟨k₀, hmem⟩
    have aux_sym_8036 : O.valuation (c l₁ * a ^ l₁) ≠ 0 := fun h0 =>
      h_step_40722 (le_antisymm (h0 ▸ hmax k₀ hmem) zero_le')
    have htwo : ∃ l₂ ∈ Finset.range (D + 1), l₂ ≠ l₁ ∧
        O.valuation (c l₂ * a ^ l₂) = O.valuation (c l₁ * a ^ l₁) := by
      by_contra hno
      push_neg at hno
      have h1 := O.valuation.map_sum_eq_of_lt (f := fun l => c l * a ^ l) hl₁ fun l hl => by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
        exact lt_of_le_of_ne (hmax l hl.1) (hno l hl.1 hl.2)
      simp only [hsum, map_zero] at h1
      exact aux_sym_8036 h1.symm
    obtain ⟨l₂, -, hl₂, heq⟩ := htwo
    obtain ⟨α₁, h₁⟩ := htv l₁ aux_sym_8036
    obtain ⟨α₂, h₂⟩ := htv l₂ (heq ▸ aux_sym_8036)
    rcases lt_or_gt_of_ne hl₂ with hlt | hlt
    · exact AuxNs6470.aux_lem_322 hzi h_step_30375 hO.2.1.le hav hlt (h₂.symm.trans (heq.trans h₁))
    · exact AuxNs6470.aux_lem_322 hzi h_step_30375 hO.2.1.le hav hlt (h₁.symm.trans (heq.symm.trans h₂))

end aux_sym_5167.aux_sym_6159
