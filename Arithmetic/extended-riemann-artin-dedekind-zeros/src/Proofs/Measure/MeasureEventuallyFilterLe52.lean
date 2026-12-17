module

public import Proofs.Measure.MeasurePrimeFilterLe10

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter

variable {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ}

theorem AuxNs2067.eventually_filter_le_lem_13 [Nonempty Γ] (h_step_45126 : AuxNs6334 sh) {𝒬 : Set ℕ} {δ : ℝ}
    (aux_sym_5513 : δ ≤ 1) (h : AuxNs2067 sh 𝒬 δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → ∀ c : Γ,
        auxDef_5374 (sh c) (1 / Fintype.card Γ) (t + Real.log q) -
          auxDef_5374 (sh c) (1 / Fintype.card Γ) t ≤ C * rexp (-δ * t) := by
  obtain ⟨A, hA1, hCB⟩ := h
  refine ⟨A, hA1, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hCB B
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact_mod_cast Fintype.card_pos
  choose K hK using fun c => log_sum_le_lem_12 (h_step_45126.1 c) (h_step_45126.aux_lem_507 c) hα hα'
  refine ⟨C + ∑ c, |K c|, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht aux_sym_9449 q h_step_25141
    h_step_290 h_step_40234 c
  set x := rexp t with hx
  have hx1 : 1 ≤ x := Real.one_le_exp aux_sym_9449
  have hx0 : 0 < x := Real.exp_pos t
  have hxA : x ^ A = rexp (A * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have hxB : x ^ B = rexp (B * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have h_step_17883 : x ^ (-δ) = rexp (-δ * t) := by rw [hx, ← Real.exp_mul, mul_comm]
  have aux_sym_1386 : (1 : ℝ) ≤ q := le_trans (by rw [← hxA]; exact Real.one_le_rpow hx1 (by linarith)) h_step_290
  have aux_sym_2439 : (0 : ℝ) < q := by linarith
  have hxx : x ≤ q * x := by nlinarith
  have hbound := ht q h_step_25141 (by rw [hxA]; exact h_step_290) (by rw [hxB]; exact h_step_40234) c
  have aux_sym_5024 := hK c x (q * x) hx1 hxx
  have h_step_28299 : Real.log x = t := Real.log_exp t
  have h_step_11388 : Real.log (q * x) = t + Real.log q := by
    rw [Real.log_mul aux_sym_2439.ne' hx0.ne', h_step_28299, add_comm]
  have h_step_17757 : Real.log (q * x / x) = Real.log q := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
  rw [h_step_28299, h_step_11388, h_step_17757] at aux_sym_5024
  have h_step_52917 : ∑' p : Nat.Primes, sh c p * Real.log p *
      (integralDef_11 (x / p) / x - integralDef_11 (q * x / p) / (q * x)) ≤
        4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
    have h0 : 0 ≤ 4 / Fintype.card Γ * Real.log q + C * x ^ (-δ) := by
      simpa using hbound ∅ (by simp)
    refine tsum_le_of_sum_le' h0 fun s => ?_
    classical
    have aux_sym_5060 := hbound (s.image Subtype.val) (by
      intro p hp
      obtain ⟨p', _, rfl⟩ := Finset.mem_image.1 hp
      exact p'.2)
    refine (le_of_eq ?_).trans aux_sym_5060
    have e := Finset.sum_image (s := s) (g := (Subtype.val : Nat.Primes → ℕ))
      (f := fun p : ℕ => sh c p * Real.log p *
        (integralDef_11 (x / p) / x - integralDef_11 (q * x / p) / (q * x)))
      fun a _ b _ hab => Subtype.val_injective hab
    exact e.symm
  have h_step_10229 : K c / x ≤ (∑ c, |K c|) * x ^ (-δ) := by
    have h1 : K c ≤ ∑ c, |K c| :=
      (le_abs_self _).trans (Finset.single_le_sum (fun c _ => abs_nonneg (K c)) (Finset.mem_univ c))
    have h2 : 1 / x ≤ x ^ (-δ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : 0 ≤ ∑ c, |K c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    calc K c / x ≤ (∑ c, |K c|) / x := div_le_div_of_nonneg_right h1 hx0.le
      _ = (∑ c, |K c|) * (1 / x) := by ring
      _ ≤ (∑ c, |K c|) * x ^ (-δ) := mul_le_mul_of_nonneg_left h2 h3
  rw [← h_step_17883]
  have habs := (abs_le.1 aux_sym_5024).2
  have h4 : 4 * (1 / (Fintype.card Γ : ℝ)) * Real.log q = 4 / Fintype.card Γ * Real.log q := by
    ring
  rw [h4] at habs
  nlinarith [h_step_52917, h_step_10229, habs]

end aux_sym_9833
