module

public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real

private theorem combinatorics_graph_le_of_nat_deg_lem (f : ℤ[X]) (hf : f ≠ 0) (r J : ℕ)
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

private theorem combinatorics_graph_le_lem_2124 {N X e : ℝ} (hN : 0 ≤ N) (k : ℕ) (hk : k ≠ 0)
    (he : e = 1 / (k : ℝ)) (h : N ^ k ≤ X) : N ≤ X ^ e := by
  calc N = (N ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hN hk).symm
    _ ≤ X ^ e := by
        rw [he, one_div]
        exact Real.rpow_le_rpow (pow_nonneg hN k) h (by positivity)

theorem combinatorics_graph_eq_lem_1788 : IsArtinGaloisEqPred704 := by
  classical
  intro C h_step_hyp_10188 h_eq_hyp_8100 h_step_hyp_1820 r A a b z hz X hX f u v D t₀ H hf IsPolyCoeffNatDegLePred6 h_step_hyp_40776 h_step_hyp_22856 ht₀ h_step_hyp_11214 hH
  have hT := hX
  simp only [absDef_404] at hT
  push_cast at hT
  set j₀ : ℕ := linearRecurrenceDef_208 r A a with h_step_hyp_41118
  set J : ℕ := linearRecurrenceDef_68 r A a b with h_log_height_sum_hyp_2
  set η : ℝ := 1 / ((a : ℝ) + 1) with h_step_hyp_62146
  set B : ℝ := (b : ℝ) + 1 with h_step_hyp_21066
  have hB : 0 < B := by positivity
  have h_lt_hyp_600 : (0 : ℝ) < J := by
    have : 0 < J := by rw [h_log_height_sum_hyp_2, linearRecurrenceDef_68]; omega
    exact_mod_cast this
  have h_le_hyp_11216 : (0 : ℝ) ≤ (sumDef_258 C r a J : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_10598 : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_24090 : (0 : ℝ) ≤ 6 * B * ((j₀ : ℝ) + r * J) := by positivity
  have h_step_hyp_11266 : (0 : ℝ) ≤ (z : ℝ) ^ (2 * (a + 1)) := pow_nonneg h_le_hyp_10598 _
  have h_mem_hyp_2700 : (0 : ℝ) ≤ (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) := pow_nonneg h_step_hyp_24090 _
  have finrank_le_lem_260 : (sumDef_258 C r a J : ℝ) ≤ X := by linarith
  have hJX : (J : ℝ) ≤ X := by linarith
  have h_le_hyp_2614 : (z : ℝ) ^ (2 * (a + 1)) ≤ X := by linarith
  have h_ideal_mem_hyp_12 : (6 * B * ((j₀ : ℝ) + r * J)) ^ (a + 1) ≤ X := by linarith
  have h_step_hyp_61424 : 0 < X := by linarith
  have h_le_hyp_9734 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_eq_hyp_6500 : (z : ℝ) ≤ X ^ (η / 2) :=
    combinatorics_graph_le_lem_2124 h_le_hyp_10598 (2 * (a + 1)) (by omega)
      (by rw [h_step_hyp_62146, div_div]; push_cast; congr 1; ring) h_le_hyp_2614
  have h_step_hyp_38690 : 6 * B * ((j₀ : ℝ) + r * J) ≤ X ^ η :=
    combinatorics_graph_le_lem_2124 h_step_hyp_24090 (a + 1) (by omega) (by rw [h_step_hyp_62146]; push_cast; ring) h_ideal_mem_hyp_12
  have h_mem_hyp_2100 : 18 * ((r : ℝ) + 1) * B ≤ z := by
    have : ((linearRecurrenceDef_214 r b : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    simp only [linearRecurrenceDef_214] at this
    push_cast at this
    linarith
  have matrix_linear_eq_lem_13028 : 1 ≤ z := by
    have : 0 < linearRecurrenceDef_214 r b := by rw [linearRecurrenceDef_214]; positivity
    omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos matrix_linear_eq_lem_13028
  have h3 : 6 * B * (j₀ : ℝ) ≤ J := by
    have : ((linearRecurrenceDef_68 r A a b : ℕ) : ℝ) = 6 * j₀ * B + 1 := by
      rw [linearRecurrenceDef_68, h_step_hyp_21066]; push_cast; ring
    rw [h_log_height_sum_hyp_2, this]
    linarith
  have h_le_hyp_15196 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_step_hyp_61424]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_eq_hyp_6500 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_hyp_43226
  have h1 := h_step_hyp_10188 f u v D h_step_hyp_22856 t₀ H z matrix_linear_eq_lem_13028
  have h_le_hyp_2358 : #{m ∈ Ioc (t₀ - ((J * 1 : ℕ) : ℤ)) (t₀ + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply combinatorics_graph_le_of_nat_deg_lem f hf r J IsPolyCoeffNatDegLePred6
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_step_hyp_56588 : (((t₀ - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_eq_hyp_1618 : (m : ℝ) ≤ ((t₀ + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_step_hyp_56588 h_eq_hyp_1618
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_card_hyp_132 := h_step_hyp_1820 r A a J X finrank_le_lem_260 f u v D m hf IsPolyCoeffNatDegLePred6 h_step_hyp_40776 h_step_hyp_22856 habs hno
    refine absurd (lt_of_lt_of_le hm.2
      ((card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) ?_ ?_).trans h_card_hyp_132)) (lt_irrefl _)
    · intro i hi
      simp only [mem_coe, mem_filter, mem_range, mul_one] at hi
      obtain ⟨h_step_hyp_1844, hiS⟩ := hi
      rw [h_step_hyp_43226, mem_filter] at hiS
      obtain ⟨-, p, hp, -, hHp, h_nat_deg_hyp, hp2⟩ := hiS
      simp only [mem_coe, mem_filter]
      exact ⟨by simpa using h_step_hyp_1844, p, hp, h_le_hyp_15196 p hHp, h_nat_deg_hyp, hp2⟩
    · intro i _ j _ hij
      exact Nat.cast_injective hij
  have h_eq_hyp_4536 := h_eq_hyp_8100 S t₀ H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_eq_hyp_4536.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_hyp_2358) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_le_hyp_13786 : (#S : ℝ) * (3 * B) ≤ H := by
    have hk : (J : ℝ) * (#S * (3 * B)) ≤ J * H := by
      linarith [mul_le_mul_of_nonneg_right h3 h_le_hyp_9734, mul_le_mul_of_nonneg_left (h_step_hyp_38690.trans hH)
        h_lt_hyp_600.le, mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 6 * B)]
    exact le_of_mul_le_mul_left hk h_lt_hyp_600
  set M : Finset ℤ := {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧
    ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_hyp_22732
  have hmid : (#M : ℝ) * (6 * B) ≤ H := by
    have h_norm_le_hyp_160 : (#M : ℝ) * z ≤ 3 * f.natDegree * H := (le_div_iff₀ hzpos).1 h1
    have hd : (f.natDegree : ℝ) ≤ r + 1 := by
      have : (f.natDegree : ℝ) ≤ r := by exact_mod_cast IsPolyCoeffNatDegLePred6
      linarith
    have hk : ((r : ℝ) + 1) * (#M * (6 * B)) ≤ ((r : ℝ) + 1) * H := by
      linarith [mul_le_mul_of_nonneg_left h_mem_hyp_2100 (Nat.cast_nonneg (α := ℝ) #M),
        mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 3 * H)]
    exact le_of_mul_le_mul_left hk (by positivity)
  have hsub : {m ∈ Ioc t₀ (t₀ + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆ M ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, h_nat_deg_hyp, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [h_step_hyp_22732, mem_filter]
      exact ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, hpz, fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_step_hyp_43226, mem_filter]
      exact ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, not_le.1 hpz, h_nat_deg_hyp, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  rw [le_div_iff₀ hB]
  linarith [mul_le_mul_of_nonneg_right hc hB.le]

end Corollaries.ArtinGaloisNs2296
