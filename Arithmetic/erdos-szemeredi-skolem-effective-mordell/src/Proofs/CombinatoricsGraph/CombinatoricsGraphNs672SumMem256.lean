module
public import Proofs.CoreArithmetic.CoreArithmeticNs1374Log64

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CombinatoricsGraphNs672
open Finset Real CoreArithmeticNs1374
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem sum_mem_lem_256 (μ : CoreArithmeticNs1810 Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.normDef_24 E = ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l ∧ E ω) := by
  unfold CoreArithmeticNs1810.normDef_24
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem combinatorics_graph_le_lem_2374 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.normDef_24 E ≤ μ.normDef_24 F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem combinatorics_graph_le_lem_2950 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E : Ω → Prop) : 0 ≤ μ.normDef_24 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem combinatorics_graph_le_lem_1054 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logDef_64 (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ a / m := div_nonneg ha hm.le
  have polynomial_rings_eq_lem_774 : a / m ≤ 1 := (div_le_one hm).mpr ham
  have diff_on_diff_exists_lem_8 : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774
  have : m * (a / m) = a := by field_simp
  unfold logDef_64
  nlinarith

private theorem abs_le_lem_302 {q : ℝ} (hq : 0 ≤ q) : logDef_64 q ≤ 1 := by
  unfold logDef_64
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem combinatorics_graph_le_lem_1458 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    IsSumLtPred30 μ X lam R ≤ 2 := by
  have matrix_linear_le_lem_796 : ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) = 1 := by
    have := sum_mem_lem_256 μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold CoreArithmeticNs1810.normDef_24
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) *
      logDef_64 (μ.normDef_24 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.normDef_24 (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := combinatorics_graph_le_lem_2950 μ hμ (fun ω => lam ω = l)
          have ha := combinatorics_graph_le_lem_2950 μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (abs_le_lem_302 (div_nonneg ha hm)) hm
      _ = 1 := by simpa using matrix_linear_le_lem_796
  unfold IsSumLtPred30
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem abs_le_lem_274 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.normDef_24 (fun ω => t < |(X ω : ℝ)|) ≤ IsSumLtPred30 μ X lam t := by
  have split : μ.normDef_24 (fun ω => t < |(X ω : ℝ)|) =
      μ.normDef_24 (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.normDef_24 (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold CoreArithmeticNs1810.normDef_24
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.normDef_24 (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.normDef_24 (fun ω => lam ω = l) *
        logDef_64 (μ.normDef_24 (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.normDef_24 (fun ω => lam ω = l)) := by
    intro s
    rw [sum_mem_lem_256 μ lam]
    refine Finset.sum_le_sum fun l _ => combinatorics_graph_le_lem_1054 (combinatorics_graph_le_lem_2950 μ hμ _) ?_
    exact combinatorics_graph_le_lem_2374 μ hμ fun ω h => h.1
  rw [split]
  unfold IsSumLtPred30
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem abs_eq_zero_lem_2 (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem abs_eq_zero_lem_260 (μ : CoreArithmeticNs1810 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.normDef_24 (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold CoreArithmeticNs1810.normDef_24
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [abs_eq_zero_lem_2] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem abs_sum_lt_lem_16 (μ : CoreArithmeticNs1810 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.sumDef_6 (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.normDef_24 (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold CoreArithmeticNs1810.sumDef_6 CoreArithmeticNs1810.normDef_24
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h_closed_hyp_32 : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, abs_eq_zero_lem_2, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [h_closed_hyp_32, Finset.card_range, abs_eq_zero_lem_2, mul_comm]

private def mvpolyPolyAbsDef_56 (μ : CoreArithmeticNs1810 Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem combinatorics_graph_le_lem_2582 (μ : CoreArithmeticNs1810 Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ mvpolyPolyAbsDef_56 μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem combinatorics_graph_eq_zero_lem_88 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, IsAbsLtPred μ₁ μ₂ X Y T = 0 := by
  refine ⟨mvpolyPolyAbsDef_56 μ₁ X + mvpolyPolyAbsDef_56 μ₂ Y, ?_⟩
  unfold IsAbsLtPred
  rw [abs_eq_zero_lem_260 μ₁ X _ fun ω hω => (combinatorics_graph_le_lem_2582 μ₁ X hω).trans (Nat.le_add_right _ _),
    abs_eq_zero_lem_260 μ₂ Y _ fun ω hω => (combinatorics_graph_le_lem_2582 μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem sum_le_lem_844 (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (h_step_hyp_2964 : ∀ t, u t ≤ g t) (h_le_hyp_7930 : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using h_le_hyp_7930
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have h_sum_mem_hyp_10 : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((h_step_hyp_2964 _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have h_dvd_hyp_98 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [h_dvd_hyp_98, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem abs_le_lem_2050 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → IsSumLtPred30 μ₁ X lam (4 * R) + IsSumLtPred30 μ₂ Y mu (4 * R) ≤
        (IsSumLtPred30 μ₁ X lam R + IsSumLtPred30 μ₂ Y mu R) / 8) :
    μ₁.sumDef_6 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_6 (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := mvpolyPolyAbsDef_56 μ₁ X + mvpolyPolyAbsDef_56 μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (combinatorics_graph_le_lem_2582 μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (combinatorics_graph_le_lem_2582 μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => IsAbsLtPred μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => IsSumLtPred30 μ₁ X lam R + IsSumLtPred30 μ₂ Y mu R with hg
  have hsum : μ₁.sumDef_6 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_6 (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [abs_sum_lt_lem_16 μ₁ X T hX, abs_sum_lt_lem_16 μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (combinatorics_graph_le_lem_2950 μ₁ h₁ _) (combinatorics_graph_le_lem_2950 μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (combinatorics_graph_le_lem_2374 μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (combinatorics_graph_le_lem_2374 μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have matrix_linear_le_lem_796 : ∀ (Ω : Type) (μ : CoreArithmeticNs1810 Ω), μ.IsSumLePred20 → ∀ E : Ω → Prop, μ.normDef_24 E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.normDef_24 E ≤ μ.normDef_24 (fun _ => True) := combinatorics_graph_le_lem_2374 μ hμ fun _ _ => trivial
      _ = 1 := by unfold CoreArithmeticNs1810.normDef_24; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := matrix_linear_le_lem_796 _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := matrix_linear_le_lem_796 _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, IsAbsLtPred]
    linarith
  have h_step_hyp_2964 : ∀ t, u t ≤ g t := fun t =>
    add_le_add (abs_le_lem_274 μ₁ h₁ X lam (Nat.cast_nonneg t))
      (abs_le_lem_274 μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have h_le_hyp_7930 : g R₁ ≤ 4 := by
    have := combinatorics_graph_le_lem_1458 μ₁ h₁ X lam R₁
    have := combinatorics_graph_le_lem_1458 μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have h_le_hyp_6628 : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have h_eq_hyp_1326 := sum_le_lem_844 u g R₁ hanti hu2 h_step_hyp_2964 h_le_hyp_7930 h_le_hyp_6628 T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end Corollaries.SumProduct.CombinatoricsGraphNs672
