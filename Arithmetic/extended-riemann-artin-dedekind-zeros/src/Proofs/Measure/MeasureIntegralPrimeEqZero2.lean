module

public import Proofs.Measure.MeasureIntegralComplex17

@[expose] public section

namespace aux_sym_10207.AuxNs4591

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace AuxNs121

theorem aux_eq_zero_lem_1056 {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F) (σ : G) {y : ℝ}
    (hy : T < y) : aux_decl_489 T F σ y = 0 := by
  unfold aux_decl_489
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h : Set.EqOn (fun u => F τ (u - y) * F (σ * τ) u) (fun _ => (0 : ℝ)) (Set.uIcc 0 T) := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    have hout : u - y ∉ Set.Icc 0 T := fun h' => by linarith [h'.1, hu.2]
    simp only [(hF τ).2.2 _ hout, zero_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

theorem exp_log_lem {p : ℕ} (hp : 0 < p) (j : ℕ) (δ : ℝ) :
    (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) =
      Real.exp (-((j : ℝ) * Real.log p) / 2) * Real.exp (-(δ * j * Real.log p)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp), ← Real.exp_add]
  congr 1
  ring

theorem integral_exp_lem_6 (T : ℝ) (F : G → ℝ → ℝ) (τ τ' : G) (y : ℝ) :
    ∫ u in (0 : ℝ)..T, expDef_29 F τ (u - y) * expDef_29 F τ' u * Real.exp (-u) =
      Real.exp (-y / 2) * ∫ u in (0 : ℝ)..T, F τ (u - y) * F τ' u := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  have h : Real.exp ((u - y) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-y / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [expDef_29]
  rw [← h]
  ring

open scoped Classical in
theorem integral_sum_eq_lem_3 (T : ℝ) (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) (p j : ℕ) (y : ℝ) :
    ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u =
      ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * aux_decl_489 T F σ y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c : G => c ^ j)
    (fun c => sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]
  rfl

open scoped Classical in
theorem aux_lem_17448 {T δ : ℝ} (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) :
    ∑ σ : G, primeComplexLogDef_2 sh σ (1 / 2 + δ) (p, j) * (aux_decl_489 T F σ (j * Real.log p) : ℂ) =
      ((Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u *
          Real.exp (-u) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.pos
  have h1 : ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u) =
      Real.exp (-(j * Real.log p) / 2) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, F τ (u - j * Real.log p) * F (c ^ j * τ) u := by
    simp only [Finset.mul_sum, integral_exp_lem_6]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  have h2 : Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..T, expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u *
        Real.exp (-u) =
      ∑ σ : G, (Real.log p * ∑ c with c ^ j = σ, sh c p) *
        (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) * aux_decl_489 T F σ (j * Real.log p) := by
    rw [h1, integral_sum_eq_lem_3, exp_log_lem hp0]
    calc _ = (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * aux_decl_489 T F σ (j * Real.log p) := by ring
      _ = ∑ σ : G, (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ((∑ c with c ^ j = σ, sh c p) * aux_decl_489 T F σ (j * Real.log p)) := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun σ _ => by ring
  have hc : (((p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) : ℝ) : ℂ) =
      (p : ℂ) ^ (-((j : ℂ) * (1 / 2 + δ))) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  rw [h2, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [primeComplexLogDef_2]
  rw [if_pos ⟨hp, hj⟩, ← hc]
  push_cast
  ring

end AuxNs121

open AuxNs121

theorem complex_log_lem_9 {T δ : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F)
    (sh : G → ℕ → ℝ) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        primeComplexLogDef_2 sh σ (1 / 2 + δ) pj * (aux_decl_489 T F σ (pj.2 * Real.log pj.1) : ℂ))
      (integralPrimeExpDef sh 0 T δ (expDef_29 F) : ℂ) := by
  classical
  have aux_sym_4786 := hT.le
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_step_17180 : ∀ p j : ℕ, T < (j : ℝ) * Real.log p →
      ∑ σ : G, primeComplexLogDef_2 sh σ (1 / 2 + δ) (p, j) * (aux_decl_489 T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [aux_eq_zero_lem_1056 aux_sym_4786 hF σ h, Complex.ofReal_zero, mul_zero]
  have h_step_50782 : ∀ p j : ℕ, ¬ (p.Prime ∧ 1 ≤ j) →
      ∑ σ : G, primeComplexLogDef_2 sh σ (1 / 2 + δ) (p, j) * (aux_decl_489 T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [primeComplexLogDef_2, if_neg h, zero_mul]
  have h_step_34892 : ∀ p j : ℕ, p.Prime → ⌊T / Real.log p⌋₊ < j → T < (j : ℝ) * Real.log p := by
    intro p j hp hj
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have := (Nat.floor_lt (div_nonneg aux_sym_4786 hl.le)).1 hj
    rwa [div_lt_iff₀ hl] at this
  have hsub : ∀ p : ℕ, p.Prime → ⌊T / Real.log p⌋₊ ≤ ⌊T / Real.log 2⌋₊ := by
    intro p hp
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_left aux_sym_4786 h_step_11388
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have aux_sym_6647 : ∀ pj ∉ ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)) ×ˢ
      Finset.Icc 1 ⌊T / Real.log 2⌋₊,
      ∑ σ : G, primeComplexLogDef_2 sh σ (1 / 2 + δ) pj * (aux_decl_489 T F σ (pj.2 * Real.log pj.1) : ℂ) = 0 := by
    rintro ⟨p, j⟩ h
    by_cases hpj : p.Prime ∧ 1 ≤ j
    · apply h_step_17180
      by_cases h_step_13302 : p ≤ ⌊Real.exp T⌋₊
      · have h_step_27973 : ⌊T / Real.log 2⌋₊ < j := by
          by_contra hc
          exact h (Finset.mem_product.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_Iic.2 h_step_13302, hpj.1, hpj.1.pos⟩, Finset.mem_Icc.2 ⟨hpj.2, not_lt.1 hc⟩⟩)
        exact h_step_34892 p j hpj.1 ((hsub p hpj.1).trans_lt h_step_27973)
      · have hp0 : (0 : ℝ) < p := by exact_mod_cast hpj.1.pos
        have h_step_18917 : T < Real.log p := by
          rw [Real.lt_log_iff_exp_lt hp0]
          exact (Nat.floor_lt (Real.exp_pos T).le).1 (not_le.1 h_step_13302)
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpj.2
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpj.1.one_lt.le)]
    · exact h_step_50782 p j hpj
  convert hasSum_sum_of_ne_finset_zero aux_sym_6647 using 1
  rw [Finset.sum_product]
  dsimp only
  unfold integralPrimeExpDef
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2.1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (hsub p hpp))
    (fun j hj2 hj => h_step_17180 p j (h_step_34892 p j hpp (by rw [Finset.mem_Icc] at hj hj2; omega))),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j hj => (aux_lem_17448 F sh hpp (Finset.mem_Icc.1 hj).1).symm
  infer_instance

end aux_sym_10207.AuxNs4591
