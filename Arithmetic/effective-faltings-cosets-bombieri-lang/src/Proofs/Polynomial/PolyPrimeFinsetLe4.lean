module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real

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

private theorem aux_le_lem_7263 {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem aux_lem_10052 : auxDef_4364 := by
  classical
  intro C h_step_8966 h_step_46470 h_step_1583 r A a b z hz X hX f u v D t₀ H hf aux_sym_8921 h_step_36023 h_step_20222 ht₀ h_step_9845 hH
  have hT := hX
  simp only [auxDef_9796] at hT
  push_cast at hT
  set j₀ : ℕ := auxDef_12113 r A a with h_step_36305
  set J : ℕ := auxDef_4090 r A a b with h_step_5234
  set η : ℝ := 1 / ((a : ℝ) + 1) with h_step_55017
  set B : ℝ := (b : ℝ) + 1 with h_step_18648
  have hB : 0 < B := by positivity
  have h_step_15765 : (0 : ℝ) < J := by
    have : 0 < J := by rw [h_step_5234, auxDef_4090]; omega
    exact_mod_cast this
  have h_step_40168 : (0 : ℝ) ≤ (aux_sym_4215 C r a J : ℝ) := Nat.cast_nonneg _
  have h_step_37791 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have h_step_21348 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have h_step_9902 : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg h_step_37791 _
  have h_step_34929 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg h_step_21348 _
  have aux_sym_8090 : (aux_sym_4215 C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have h_step_9683 : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have h_step_9326 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have h_step_54353 : 0 < X := by linarith
  have h_step_34670 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_step_37400 : (z : ℝ) ≤ X ^ (η / 2) :=
    aux_le_lem_7263 h_step_37791 (2 * (a + 1)) (by omega)
      (by rw [h_step_55017, div_div]; push_cast; congr 1; ring) h_step_9683
  have h_step_34167 : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    aux_le_lem_7263 h_step_21348 (a + 1) (by omega) (by rw [h_step_55017]; push_cast; ring) h_step_9326
  have h_step_27280 : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((auxDef_12503 r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [auxDef_12503] at this
    push_cast at this
    linarith
  have aux_sym_10234 : 1 ≤ z := by
    have : 0 < auxDef_12503 r b := by rw [auxDef_12503]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos aux_sym_10234
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((auxDef_4090 r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [auxDef_4090, h_step_18648]; push_cast; ring
    rw [h_step_5234, this]
    linarith
  have h_step_55233 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_step_54353]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_step_37400 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_38171
  have h1 := h_step_8966 f u v D h_step_20222 t₀ H z aux_sym_10234
  have h_step_8679 : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply le_of_poly_finset_lem f hf r J aux_sym_8921
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_step_50089 : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_step_9441 : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_step_50089 h_step_9441
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_step_40890 := h_step_1583 r A a J X aux_sym_8090 f u v D m hf aux_sym_8921 h_step_36023 h_step_20222 habs hno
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
  have h_step_26231 := h_step_46470 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_step_26231.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_step_8679) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_step_49971 : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 h_step_34670, mul_le_mul_of_nonneg_left (h_step_34167.trans hH)
        h_step_15765.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk h_step_15765
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_20107
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have h_step_51707 : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast aux_sym_8921
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left h_step_27280 (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_step_24723, p, hp, h_step_2415, h_step_5827, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [h_step_20107, mem_filter]
      exact ⟨h_step_24723, p, hp, h_step_2415, hpz, fun h => h_step_5827 (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_step_38171, mem_filter]
      exact ⟨h_step_24723, p, hp, h_step_2415, not_le.1 hpz, h_step_5827, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end AuxNs3019.AuxNs5030
