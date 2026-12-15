module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial Finset Filter Real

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

theorem combinatorics_graph_eq_lem_4982 : IsPolynomialRingsEqPred1318 := by
  classical
  intro h_step_hyp_10188 h_eq_hyp_8100 h_step_hyp_1820 r A η δ hη hδ
  obtain ⟨j₀, prop_fld_236⟩ := h_step_hyp_1820 r A η hη
  set J : ℕ := ⌈3 * (j₀ : ℝ) / δ⌉₊ + 1 with h_log_height_sum_hyp_2
  refine ⟨⌈9 * (r : ℝ) / δ⌉₊ + 1, fun z hz => ?_⟩
  obtain ⟨X₁, hX₁⟩ := prop_fld_236 J
  have matrix_linear_eq_lem_13028 : 1 ≤ z := le_trans (Nat.le_add_left _ _) hz
  have hzpos : (0 : ℝ) < z := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos matrix_linear_eq_lem_13028
  have h_lt_hyp_600 : (0 : ℝ) < J := by rw [h_log_height_sum_hyp_2]; positivity
  have hJ1 : (1 : ℝ) ≤ J := by
    rw [h_log_height_sum_hyp_2]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈3 * (j₀ : ℝ) / δ⌉₊]
  have h_eq_hyp_32 : 9 * (r : ℝ) ≤ z * δ := by
    have hc : ⌈9 * (r : ℝ) / δ⌉₊ ≤ z := by omega
    exact (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans (by exact_mod_cast hc))
  have h3 : 3 * (j₀ : ℝ) ≤ J * δ := by
    refine (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans ?_)
    rw [h_log_height_sum_hyp_2]; push_cast; linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ X in atTop, X₁ ≤ X ∧ (J : ℝ) ≤ X ∧ (z : ℝ) ≤ X ^ (η / 2) ∧
      (j₀ : ℝ) + r * J ≤ δ * X ^ η / 3 := by
    refine (eventually_ge_atTop X₁).and ((eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _).and ?_))
    filter_upwards [(tendsto_rpow_atTop hη).eventually_ge_atTop (3 * ((j₀ : ℝ) + r * J) / δ)]
      with X hX
    rw [div_le_iff₀ hδ] at hX
    linarith
  obtain ⟨X₀, h_step_hyp_40824⟩ := eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  refine ⟨X₀, fun X hX f u v D a H hf IsPolyCoeffNatDegLePred6 h_step_hyp_40776 h_step_hyp_22856 ha h_mem_hyp_4096 hH => ?_⟩
  obtain ⟨h_step_hyp_19778, h_le_hyp_6646, h_eq_hyp_6500, h_step_hyp_38690⟩ := h_step_hyp_40824 X hX
  have h_step_hyp_61424 : 0 < X := by linarith
  have h_le_hyp_9734 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h_le_hyp_15196 : ∀ p : ℕ, H < p * z → X ^ (η / 2) < p := by
    intro p hp
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← rpow_add h_step_hyp_61424]; ring_nf
    have hpz : (H : ℝ) < p * z := by exact_mod_cast hp
    by_contra hle
    push Not at hle
    have : (p : ℝ) * z ≤ X ^ (η / 2) * X ^ (η / 2) :=
      mul_le_mul hle h_eq_hyp_6500 (by positivity) (by positivity)
    linarith
  set S : Finset ℤ := {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ H < p * z ∧
    ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} with h_step_hyp_43226
  have h1 := h_step_hyp_10188 f u v D h_step_hyp_22856 a H z matrix_linear_eq_lem_13028
  have h_le_hyp_2358 : #{m ∈ Ioc (a - ((J * 1 : ℕ) : ℤ)) (a + (H : ℤ)) |
      j₀ < #{i ∈ range J | m + ((i * 1 : ℕ) : ℤ) ∈ S}} ≤ r * J := by
    apply combinatorics_graph_le_of_nat_deg_lem f hf r J IsPolyCoeffNatDegLePred6
    intro m hm
    rw [mem_filter] at hm
    by_contra hno
    push Not at hno
    obtain ⟨hlo, hhi⟩ := mem_Ioc.1 hm.1
    have h_step_hyp_56588 : (((a - ((J * 1 : ℕ) : ℤ) : ℤ)) : ℝ) < m := by exact_mod_cast hlo
    have h_eq_hyp_1618 : (m : ℝ) ≤ ((a + (H : ℤ) : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast [mul_one] at h_step_hyp_56588 h_eq_hyp_1618
    have habs : |(m : ℝ)| ≤ 2 * X := by rw [abs_le]; constructor <;> linarith
    have h_card_hyp_132 := hX₁ X h_step_hyp_19778 f u v D m hf IsPolyCoeffNatDegLePred6 h_step_hyp_40776 h_step_hyp_22856 habs hno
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
  have h_eq_hyp_4536 := h_eq_hyp_8100 S a H 1 J j₀ Nat.one_pos (filter_subset _ _)
  have hS' : J * #S ≤ j₀ * (H + J * 1) + J * (r * J) :=
    h_eq_hyp_4536.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_le_hyp_2358) _)
  have hSR : (J : ℝ) * #S ≤ j₀ * (H + J) + J * (r * J) := by
    have := (Nat.cast_le (α := ℝ)).2 hS'
    push_cast [mul_one] at this
    linarith
  have h_le_hyp_13786 : (#S : ℝ) ≤ 2 * δ * H / 3 := by
    have hk : (J : ℝ) * #S ≤ J * (2 * δ * H / 3) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h_le_hyp_9734, mul_le_mul_of_nonneg_left h_step_hyp_38690 h_lt_hyp_600.le,
        mul_le_mul_of_nonneg_left hH (mul_nonneg hδ.le h_lt_hyp_600.le)]
    exact le_of_mul_le_mul_left hk h_lt_hyp_600
  have hmid : 3 * (f.natDegree : ℝ) * H / z ≤ δ * H / 3 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    have hd : (f.natDegree : ℝ) ≤ r := by exact_mod_cast IsPolyCoeffNatDegLePred6
    nlinarith [mul_le_mul_of_nonneg_right hd h_le_hyp_9734, mul_le_mul_of_nonneg_right h_eq_hyp_32 h_le_hyp_9734]
  have hsub : {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval m} ⊆
      {m ∈ Ioc a (a + (H : ℤ)) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
        (p : ℤ) ^ 2 ∣ f.eval m} ∪ S := by
    intro m hm
    rw [mem_filter] at hm
    obtain ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, h_nat_deg_hyp, hp2⟩ := hm
    rw [mem_union]
    by_cases hpz : p * z ≤ H
    · left
      rw [mem_filter]
      exact ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, hpz, fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left h _), hp2⟩
    · right
      rw [h_step_hyp_43226, mem_filter]
      exact ⟨h_ne_zero_hyp_884, p, hp, h_norm_lt_hyp_2, not_le.1 hpz, h_nat_deg_hyp, hp2⟩
  have hc := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  push_cast at hc
  exact hc.trans (by linarith)

end Corollaries
