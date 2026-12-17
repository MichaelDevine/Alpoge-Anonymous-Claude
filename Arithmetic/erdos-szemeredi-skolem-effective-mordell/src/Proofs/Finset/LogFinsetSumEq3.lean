module
public import Proofs.Finset.LogFinsetSum3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.LogFinsetNs8
open Finset Real LogFinsetNs3
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem sum_eq_lem_92 (μ : aux_sym_4778 Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.aux_sym_10912 E = ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l ∧ E ω) := by
  unfold aux_sym_4778.aux_sym_10912
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem aux_le_lem_8130 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.aux_sym_10912 E ≤ μ.aux_sym_10912 F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem aux_le_lem_10016 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (E : Ω → Prop) : 0 ≤ μ.aux_sym_10912 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem aux_le_lem_3687 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * logDef_113 (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have aux_sym_2439 : 0 ≤ a / m := div_nonneg ha hm.le
  have aux_sym_1386 : a / m ≤ 1 := (div_le_one hm).mpr ham
  have aux_sym_5417 : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos aux_sym_2439 aux_sym_1386
  have : m * (a / m) = a := by field_simp
  unfold logDef_113
  nlinarith

private theorem aux_le_lem_1315 {q : ℝ} (hq : 0 ≤ q) : logDef_113 q ≤ 1 := by
  unfold logDef_113
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem aux_le_lem_5019 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    finsetSumDef_136 μ X lam R ≤ 2 := by
  have aux_sym_3753 : ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) = 1 := by
    have := sum_eq_lem_92 μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold aux_sym_4778.aux_sym_10912
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) *
      logDef_113 (μ.aux_sym_10912 (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.aux_sym_10912 (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := aux_le_lem_10016 μ hμ (fun ω => lam ω = l)
          have ha := aux_le_lem_10016 μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (aux_le_lem_1315 (div_nonneg ha hm)) hm
      _ = 1 := by simpa using aux_sym_3753
  unfold finsetSumDef_136
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem aux_le_lem_1160 (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.aux_sym_10912 (fun ω => t < |(X ω : ℝ)|) ≤ finsetSumDef_136 μ X lam t := by
  have split : μ.aux_sym_10912 (fun ω => t < |(X ω : ℝ)|) =
      μ.aux_sym_10912 (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.aux_sym_10912 (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold aux_sym_4778.aux_sym_10912
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.aux_sym_10912 (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.aux_sym_10912 (fun ω => lam ω = l) *
        logDef_113 (μ.aux_sym_10912 (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.aux_sym_10912 (fun ω => lam ω = l)) := by
    intro s
    rw [sum_eq_lem_92 μ lam]
    refine Finset.sum_le_sum fun l _ => aux_le_lem_3687 (aux_le_lem_10016 μ hμ _) ?_
    exact aux_le_lem_8130 μ hμ fun ω h => h.1
  rw [split]
  unfold finsetSumDef_136
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem aux_eq_lem_345 (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem aux_eq_zero_lem_1215 (μ : aux_sym_4778 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.aux_sym_10912 (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold aux_sym_4778.aux_sym_10912
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [aux_eq_lem_345] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem sum_lt_lem_34 (μ : aux_sym_4778 Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.sumDef_7 (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.aux_sym_10912 (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold aux_sym_4778.sumDef_7 aux_sym_4778.aux_sym_10912
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h_step_10179 : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, aux_eq_lem_345, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [h_step_10179, Finset.card_range, aux_eq_lem_345, mul_comm]

private def auxDef_10087 (μ : aux_sym_4778 Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem aux_le_lem_8933 (μ : aux_sym_4778 Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ auxDef_10087 μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem aux_eq_zero_lem_310 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, auxDef_45 μ₁ μ₂ X Y T = 0 := by
  refine ⟨auxDef_10087 μ₁ X + auxDef_10087 μ₂ Y, ?_⟩
  unfold auxDef_45
  rw [aux_eq_zero_lem_1215 μ₁ X _ fun ω hω => (aux_le_lem_8933 μ₁ X hω).trans (Nat.le_add_right _ _),
    aux_eq_zero_lem_1215 μ₂ Y _ fun ω hω => (aux_le_lem_8933 μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem sum_le_lem_251 (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (h_step_2567 : ∀ t, u t ≤ g t) (h_step_28395 : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using h_step_28395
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
    have h_step_5219 : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((h_step_2567 _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have h_step_21241 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [h_step_21241, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem aux_le_lem_8796 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.sumDef_69) (h₂ : μ₂.sumDef_69) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → finsetSumDef_136 μ₁ X lam (4 * R) + finsetSumDef_136 μ₂ Y mu (4 * R) ≤
        (finsetSumDef_136 μ₁ X lam R + finsetSumDef_136 μ₂ Y mu R) / 8) :
    μ₁.sumDef_7 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_7 (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := auxDef_10087 μ₁ X + auxDef_10087 μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (aux_le_lem_8933 μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (aux_le_lem_8933 μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => auxDef_45 μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => finsetSumDef_136 μ₁ X lam R + finsetSumDef_136 μ₂ Y mu R with hg
  have hsum : μ₁.sumDef_7 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_7 (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [sum_lt_lem_34 μ₁ X T hX, sum_lt_lem_34 μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (aux_le_lem_10016 μ₁ h₁ _) (aux_le_lem_10016 μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (aux_le_lem_8130 μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (aux_le_lem_8130 μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have aux_sym_3753 : ∀ (Ω : Type) (μ : aux_sym_4778 Ω), μ.sumDef_69 → ∀ E : Ω → Prop, μ.aux_sym_10912 E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.aux_sym_10912 E ≤ μ.aux_sym_10912 (fun _ => True) := aux_le_lem_8130 μ hμ fun _ _ => trivial
      _ = 1 := by unfold aux_sym_4778.aux_sym_10912; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := aux_sym_3753 _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := aux_sym_3753 _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, auxDef_45]
    linarith
  have h_step_2567 : ∀ t, u t ≤ g t := fun t =>
    add_le_add (aux_le_lem_1160 μ₁ h₁ X lam (Nat.cast_nonneg t))
      (aux_le_lem_1160 μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have h_step_28395 : g R₁ ≤ 4 := by
    have := aux_le_lem_5019 μ₁ h₁ X lam R₁
    have := aux_le_lem_5019 μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have h_step_23750 : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have h_step_7688 := sum_le_lem_251 u g R₁ hanti hu2 h_step_2567 h_step_28395 h_step_23750 T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end AuxNs3019.AuxNs6261.LogFinsetNs8
