module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly119

@[expose] public section

noncomputable section

namespace AuxNs3019

open Polynomial Finset Filter Real

private theorem le_of_poly_finset_lem (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
    (hr : f.natDegree ≤ r) (E : Finset ℤ)
    (hE : ∀ m ∈ E, ∃ i < J, f.eval (m + (i : ℤ)) = 0) : #E ≤ r * J := by
  classical
  calc #E ≤ #((f.roots.toFinset ×ˢ range J).image (fun q => q.1 - (q.2 : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨i, hi, h0⟩ := hE m hm
        rw [mem_image]
        refine ⟨(m + i, i), ?_, by ring⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ r * J := by
        gcongr
        exact (Multiset.toFinset_card_le _).trans ((card_roots' f).trans hr)

theorem aux_lem_26497 : auxDef_11185 := by
  classical
  intro h_step_8966 h_step_46470 h_step_1583 r A η δ hη hδ
  obtain ⟨j₀, aux_sym_1391⟩ := h_step_1583 r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with h_step_5234
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := aux_sym_1391 J
  have aux_sym_10234 : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos aux_sym_10234
  have h_step_15765 : (0 : ℝ) < J := by rw [h_step_5234]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [h_step_5234]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have h_step_256 : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [h_step_5234]; push_cast; linarith
  have aux_sym_398 : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, h_step_36059⟩ := eventually_atTop.1 aux_sym_398
  refine ⟨X₀, fun X hX f u v D a H hf aux_sym_8921 h_step_36023 h_step_20222 ha h_step_52633 hH => ?_⟩
  obtain ⟨h_step_17510, h_step_23792, h_step_37400, h_step_34167⟩ := h_step_36059 X hX
  have h_step_54353 : 0 < X := by linarith
  have h_step_34670 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_step_55233 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_step_54353]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_step_37400 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_38171
  have h1 := h_step_8966 f u v D h_step_20222 a H z aux_sym_10234
  have h_step_8679 : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply le_of_poly_finset_lem f hf r J aux_sym_8921
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_step_50089 : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_step_9441 : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_step_50089 h_step_9441
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_step_40890 := hX₁ X h_step_17510 f u v D m hf aux_sym_8921 h_step_36023 h_step_20222 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans h_step_40890)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨h_step_1603, hiS⟩ := hi
      rw [h_step_38171, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, h_step_5827, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using h_step_1603, p, hp, h_step_55233 p hHp, h_step_5827, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have h_step_26231 := h_step_46470 S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_step_26231.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_step_8679) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_step_49971 : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h_step_34670, mul_le_mul_of_nonneg_left h_step_34167 h_step_15765.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le h_step_15765.le)]
    exact le_of_mul_le_mul_left hk h_step_15765
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast aux_sym_8921
    nlinarith [mul_le_mul_of_nonneg_right hd h_step_34670, mul_le_mul_of_nonneg_right h_step_256 h_step_34670]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_step_24723, p, hp, h_step_2415, h_step_5827, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨h_step_24723, p, hp, h_step_2415, hpz, fun h => h_step_5827 (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_step_38171, mem_filter]
      exact ⟨h_step_24723, p, hp, h_step_2415, not_le.1 hpz, h_step_5827, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end AuxNs3019
