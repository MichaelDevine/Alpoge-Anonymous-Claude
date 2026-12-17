module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableExpNnreal
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3800

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

private theorem exp_mem_lem_6 (g : aux_sym_6503) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.aux_sym_2084 i := by
  refine ⟨?_, le_rfl⟩
  have hη := g.fld_2681
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) g.fld_2271

private theorem finset_card_iff_lem_5 {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hanti : ∀ m m', m ≤ m' → P m' → P m) (hn : ∀ m, n ≤ m → ¬ P m) (m : ℕ) :
    m < ((Finset.range n).filter P).card ↔ P m := by
  constructor
  · intro h
    by_contra hP
    have hsub : (Finset.range n).filter P ⊆ Finset.range m := by
      intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
      by_contra hc
      exact hP (hanti m m' (not_lt.mp hc) hm'.2)
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · intro hP
    have hmn : m < n := by
      by_contra hc
      exact hn m (not_lt.mp hc) hP
    have hsub : Finset.range (m + 1) ⊆ (Finset.range n).filter P := by
      intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_range] at hm' ⊢
      exact ⟨by omega, hanti m' m (by omega) hP⟩
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega

def expNnrealFinsetDef (g : aux_sym_6503) (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (θ : ℝ) : AuxNs38 g where
  φ := fun _ => 1
  f := fun i => ((Finset.range n).filter fun m => θ < (b m (g.β * Real.exp ((i + 1) * g.η)) : ℝ)).card
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem le_of_nnreal_lem_2 (g : aux_sym_6503) (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (θ : ℝ) (i : ℕ) :
    (expNnrealFinsetDef g n b θ).f i ≤ n := by
  show ((Finset.range n).filter _).card ≤ n
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem lt_of_nnreal_lem_10 {g : aux_sym_6503} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (ht : g.AuxNs4445 b) {θ : ℝ}
    (hθ : 0 ≤ θ) (m : ℕ) (μ : ℝ) :
    (expNnrealFinsetDef g n b θ).aux_sym_3831 m μ = if θ < (b m μ : ℝ) then 1 else 0 := by
  have hmono : ∀ ν, Antitone fun k => b k ν := fun ν => antitone_nat_of_succ_le fun k => hb.2.2.1 k ν
  show (∑ i ∈ Finset.range g.K, if m < (expNnrealFinsetDef g n b θ).f i then
      (expNnrealFinsetDef g n b θ).φ i * (g.aux_sym_2084 i).indicator 1 μ else 0) = _
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [g.finset_indicator_eq_of_nnreal_lem (fun i => m < (expNnrealFinsetDef g n b θ).f i) (expNnrealFinsetDef g n b θ).φ hi hμ]
    have hr := exp_mem_lem_6 g i
    have h_step_2030 : m < (expNnrealFinsetDef g n b θ).f i ↔ θ < (b m μ : ℝ) := by
      show m < ((Finset.range n).filter _).card ↔ _
      rw [finset_card_iff_lem_5 (P := fun k => θ < (b k (g.β * Real.exp ((i + 1) * g.η)) : ℝ))]
      · rw [ht.1 m i hi _ hr μ hμ]
      · intro k k' hkk' hP
        exact lt_of_lt_of_le hP (by exact_mod_cast hmono _ hkk')
      · intro k hk hP
        rw [hb.2.2.2 k hk] at hP
        simp only [Pi.zero_apply, NNReal.coe_zero] at hP
        exact absurd hP (not_lt.mpr hθ)
    simp only [h_step_2030]
    split_ifs <;> rfl
  · push Not at h
    rw [g.finset_indicator_eq_zero_of_nnreal_lem (fun i => m < (expNnrealFinsetDef g n b θ).f i) (expNnrealFinsetDef g n b θ).φ h,
      ht.2 m μ h, NNReal.coe_zero]
    simp only [not_lt.mpr hθ, ite_false]

theorem le_of_nnreal_lem_111 {g : aux_sym_6503} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (ht : g.AuxNs4445 b)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    AuxNs5949 n (expNnrealFinsetDef g n b θ).aux_sym_3831 ∧ g.AuxNs4445 (expNnrealFinsetDef g n b θ).aux_sym_3831 ∧
      ∀ m μ, (expNnrealFinsetDef g n b θ).aux_sym_3831 m μ ≤ 1 :=
  ⟨AuxNs38.aux_lem_32991 _ (le_of_nnreal_lem_2 g n b θ), AuxNs38.aux_lem_25197 _, AuxNs38.aux_le_lem_2961 _⟩

theorem finset_sum_le_lem_118 {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) ≤ x ∧
      x ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) + (L : ℝ)⁻¹ := by
  have h_step_25146 : (0 : ℝ) < L := by exact_mod_cast hL
  set N := ⌈(L : ℝ) * x⌉₊ with hN
  have h_step_10567 : N ≤ L := Nat.ceil_le.mpr (by nlinarith)
  have hiff : ∀ l : ℕ, ((l : ℝ) + 1) / L < x ↔ l < N - 1 := by
    intro l
    rw [div_lt_iff₀ h_step_25146, mul_comm x]
    have := (Nat.lt_ceil (a := (L : ℝ) * x) (n := l + 1))
    push_cast at this
    rw [← this]
    omega
  have hsum : ∑ l ∈ Finset.range L, (if ((l : ℝ) + 1) / L < x then (1 : ℝ) else 0) = ((N - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : (Finset.range L).filter (fun l : ℕ => ((l : ℝ) + 1) / L < x) = Finset.range (N - 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, hiff]
      omega
    rw [this, Finset.card_range]
  rw [hsum]
  have aux_sym_10764 : (L : ℝ) * x ≤ N := Nat.le_ceil _
  have hlo : ((N - 1 : ℕ) : ℝ) ≤ (L : ℝ) * x := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]
      simp only [Nat.zero_sub, Nat.cast_zero]
      positivity
    · have : N - 1 < N := by omega
      exact (Nat.lt_ceil.mp this).le
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 ≥ N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp
    · rw [Nat.cast_sub (by omega)]; simp
  constructor
  · rw [inv_mul_le_iff₀ h_step_25146]
    linarith
  · rw [← mul_add_one, le_inv_mul_iff₀ h_step_25146]
    linarith

theorem exp_finset_le_of_nnreal_lem {g : aux_sym_6503} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : AuxNs5949 n b) (ht : g.AuxNs4445 b)
    (h1 : ∀ m μ, b m μ ≤ 1) {L : ℕ} (hL : 1 ≤ L) :
    integralNnrealFinsetDef_5 n b ≤ (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, integralNnrealFinsetDef_5 n (expNnrealFinsetDef g n b (((l : ℝ) + 1) / L)).aux_sym_3831 +
      n * (g.β * Real.exp (g.K * g.η)) / L := by
  have h_step_25146 : (0 : ℝ) < L := by exact_mod_cast hL
  set E := g.β * Real.exp (g.K * g.η) with hE
  set I := Set.Ioc g.β E with hI
  have hβ := g.fld_2271
  have h_step_19759 : I ⊆ Set.Ioi (0 : ℝ) := fun μ hμ => lt_trans hβ hμ.1
  have hIfin : MeasureTheory.volume I ≠ ⊤ := measure_Ioc_lt_top.ne
  have hθ : ∀ l : ℕ, (0 : ℝ) ≤ ((l : ℝ) + 1) / L := fun l => by positivity
  set s : ℕ → ℕ → ℝ → ℝ≥0 := fun l => (expNnrealFinsetDef g n b (((l : ℝ) + 1) / L)).aux_sym_3831 with hs
  have hsS : ∀ l, AuxNs5949 n (s l) ∧ g.AuxNs4445 (s l) ∧ ∀ m μ, s l m μ ≤ 1 :=
    fun l => le_of_nnreal_lem_111 hb ht (hθ l)
  have h_step_23599 : ∀ a : ℕ → ℝ → ℝ≥0, g.AuxNs4445 a → ∀ m,
      ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) = ∫ μ in I, (a m μ : ℝ) := by
    intro a ha m
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi h_step_19759 fun μ hμ => ?_
    rw [g.eq_zero_of_exp_nnreal_lem ha m hμ.2, NNReal.coe_zero]
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (a m)) → (∀ m μ, a m μ ≤ 1) → ∀ m,
      MeasureTheory.IntegrableOn (fun μ => (a m μ : ℝ)) I := by
    intro a hm aux_sym_4153 m
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) hIfin
      (hm m).coe_nnreal_real.aestronglyMeasurable (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast aux_sym_4153 m μ
  have aux_sym_2202 : ∀ m, ∀ μ, (b m μ : ℝ) ≤
      (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, (s l m μ : ℝ)) + (L : ℝ)⁻¹ := by
    intro m μ
    have h_step_12413 := (finset_sum_le_lem_118 hL (NNReal.coe_nonneg (b m μ)) (by exact_mod_cast h1 m μ)).2
    convert h_step_12413 using 4 with l _
    show (((expNnrealFinsetDef g n b (((l : ℝ) + 1) / L)).aux_sym_3831 m μ : ℝ≥0) : ℝ) = _
    rw [lt_of_nnreal_lem_10 hb ht (hθ l)]
    split_ifs <;> simp
  have hm1 : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤
      (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in Set.Ioi (0 : ℝ), (s l m μ : ℝ)) + (L : ℝ)⁻¹ * E := by
    intro m
    rw [h_step_23599 b ht m]
    simp_rw [h_step_23599 _ (hsS _).2.1 m]
    have hsi : ∀ l, MeasureTheory.IntegrableOn (fun μ => (s l m μ : ℝ)) I :=
      fun l => hint (s l) (hsS l).1.1 (hsS l).2.2 m
    calc ∫ μ in I, (b m μ : ℝ)
        ≤ ∫ μ in I, ((L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, (s l m μ : ℝ)) + (L : ℝ)⁻¹) := by
          refine MeasureTheory.setIntegral_mono_on (hint b hb.1 h1 m) ?_ measurableSet_Ioc fun μ _ => aux_sym_2202 m μ
          exact ((MeasureTheory.integrable_finsetSum _ fun l _ => hsi l).const_mul _).add
            (MeasureTheory.integrableOn_const hIfin)
      _ = (L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in I, (s l m μ : ℝ)) + (L : ℝ)⁻¹ * (E - g.β) := by
          rw [MeasureTheory.integral_add ((MeasureTheory.integrable_finsetSum _ fun l _ => hsi l).const_mul _)
            (MeasureTheory.integrableOn_const hIfin), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun l _ => hsi l, MeasureTheory.setIntegral_const, hI,
            MeasureTheory.Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by
              have : (1 : ℝ) ≤ Real.exp (g.K * g.η) := Real.one_le_exp (by have := g.fld_2681; positivity)
              nlinarith), smul_eq_mul, mul_comm (E - g.β)]
      _ ≤ _ := by
          gcongr
          linarith
  unfold integralNnrealFinsetDef_5
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ m ∈ Finset.range n, ((L : ℝ)⁻¹ * (∑ l ∈ Finset.range L, ∫ μ in Set.Ioi (0 : ℝ), (s l m μ : ℝ)) +
          (L : ℝ)⁻¹ * E) := Finset.sum_le_sum fun m _ => hm1 m
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring

end aux_sym_10207.AuxNs3800

end
