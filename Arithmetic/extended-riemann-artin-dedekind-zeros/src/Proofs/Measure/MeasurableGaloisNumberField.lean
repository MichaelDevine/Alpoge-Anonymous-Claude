module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurable_lem_26 {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurable_lem_135 {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (aux_sym_2208 a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurable_lem_26 hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold aux_sym_2208
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem log_eq_of_exp_lem (g : aux_sym_6503) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have aux_sym_1247 : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem log_le_of_exp_lem_11 (g : aux_sym_6503) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have aux_sym_4200 : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 aux_sym_4200
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have h_step_39851 : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, aux_sym_4200]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold aux_sym_6503.aux_sym_2084
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem le_of_exp_lem_26 (g : aux_sym_6503) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (aux_sym_6647 : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    AuxNs5949 m (aux_sym_2208 a₀ f) ∧ g.AuxNs4445 (aux_sym_2208 a₀ f) ∧ ∀ d μ, aux_sym_2208 a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, aux_sym_2208 a₀ f d μ ≤ 1 := by
    intro d μ; unfold aux_sym_2208; split_ifs <;> simp
  refine ⟨⟨fun d => measurable_lem_135 g.fld_2681 hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold aux_sym_2208
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold aux_sym_2208
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.fld_2271
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold aux_sym_2208
    rw [hcell _ _ ((log_eq_of_exp_lem g ha hμ).trans (log_eq_of_exp_lem g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold aux_sym_2208
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := aux_sym_6647 _ (log_le_of_exp_lem_11 g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem aux_eq_lem_15988 {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : aux_sym_7892 η ψ s u = aux_sym_7892 η ψ s u' := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e1 : ∀ v : ℝ, v / (η / M) = v / η * M := fun v => by field_simp
  have key : ∀ v : ℝ, ((s * M : ℕ) : ℤ) ≤ ⌊v / (η / M)⌋ ↔ (s : ℝ) * η ≤ v := by
    intro v
    rw [Int.le_floor, e1]
    push_cast
    constructor
    · intro hh
      have : (s : ℝ) ≤ v / η := le_of_mul_le_mul_right hh hM'
      rwa [le_div_iff₀ hη] at this
    · intro hh
      have : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
      exact mul_le_mul_of_nonneg_right this hM'.le
  have f1 : ∀ v : ℝ, (s : ℝ) * η ≤ v → ⌊(v - s * η) / η⌋₊ = ⌊v / (η / M)⌋.toNat / M - s := by
    intro v aux_sym_6589
    have aux_sym_4750 : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have aux_sym_7858 : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have aux_sym_755 := Nat.floor_add_natCast (sub_nonneg.2 aux_sym_4750) s
    rw [sub_add_cancel] at aux_sym_755
    rw [e2, aux_sym_7858]
    omega
  unfold aux_sym_7892
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem aux_le_lem_3623 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ aux_sym_7892 η (fun j => (ψ j : ℝ)) s u := by
  unfold aux_sym_7892; split_ifs <;> positivity

theorem aux_eq_lem_3362 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : aux_sym_4541 η' l n F i τ u = aux_sym_4541 η' l n F i τ u' := by
  simp only [aux_sym_4541, aux_sym_287, h]

theorem aux_eq_zero_lem_865 {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : aux_sym_4541 η' l n F i τ u = 0 := by
  unfold aux_sym_4541
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold aux_sym_287
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem aux_le_lem_6003 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : aux_sym_4541 η' l n F i τ u ≤ n := by
  unfold aux_sym_4541 aux_sym_287
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem aux_sym_939 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨3, fun AuxStruct101 R hx k => ?_⟩⟩
  have hx0 : 0 < AuxStruct101.x := by linarith
  have h_step_51966 : 1 ≤ Real.log AuxStruct101.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h_step_6479 : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.fld_972
  have aux_sym_600 : 0 < AuxStruct101.η / R.M₀ := div_pos h_step_6479 hM
  have aux_sym_5944 : 0 < R.Z := by linarith [R.aux_sym_5516]
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos aux_sym_5944 _) R.fld_2191
  have h_step_25397 : R.fld_1227.η = AuxStruct101.η / R.M₀ := R.fld_1830
  have hK : (R.fld_1227.K : ℝ) * R.fld_1227.η = R.fld_1757 * (AuxStruct101.η / R.M₀) + Real.log AuxStruct101.x := by
    rw [R.fld_180, h_step_25397, ← AuxStruct101.aux_sym_8422]; push_cast; field_simp
  have ha : AuxStruct101.a₀ = R.fld_1227.β * Real.exp (R.fld_1227.K * R.fld_1227.η) := by
    show AuxStruct101.h * AuxStruct101.x = _
    rw [hK, R.exp_fld_3, mul_assoc, ← Real.exp_add,
      show -(↑R.fld_1757 * (AuxStruct101.η / ↑R.M₀)) + (↑R.fld_1757 * (AuxStruct101.η / ↑R.M₀) + Real.log AuxStruct101.x) = Real.log AuxStruct101.x by ring,
      Real.exp_log hx0]
  have aux_sym_2439 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_36067 : 2 * Real.log R.q₀ ≤ R.fld_1227.K * R.fld_1227.η := by
    have hβ := R.fld_1227.fld_2271
    have e1 : R.fld_1227.β * (R.q₀ : ℝ) ^ 2 ≤ AuxStruct101.h * AuxStruct101.x := by
      have := R.fld_1137; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.fld_1227.K * R.fld_1227.η) := by
      have aux_sym_7858 : AuxStruct101.h * AuxStruct101.x = R.fld_1227.β * Real.exp (R.fld_1227.K * R.fld_1227.η) := ha
      rw [aux_sym_7858] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.fld_1757 : ℝ) * (AuxStruct101.η / R.M₀) := by positivity
  have h_step_55359 : AuxStruct101.x ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := by
    have aux_sym_7560 : 1 ≤ Real.log AuxStruct101.x ^ 2 := one_le_pow₀ h_step_51966
    have := mul_le_mul_of_nonneg_left aux_sym_7560 hx0.le
    linarith
  have h_step_5407 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ (AuxStruct101.aux_sym_3042 : ℝ) := Nat.le_ceil _
  have h_step_14225 : 1 ≤ AuxStruct101.aux_sym_3042 := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 h_step_55359)
  have h_step_32201 : AuxStruct101.x * Real.log AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ (3 : ℝ) := by
    have hl : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log AuxStruct101.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have h_step_48475 : AuxStruct101.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : AuxStruct101.x ^ (3 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.fld_404])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ aux_sym_2439
    have aux_sym_7858 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.alg_hom_card_fld]
  have h_step_17631 : AuxStruct101.aux_sym_3042 ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (AuxStruct101.sc.n : ℝ) ≤ AuxStruct101.aux_sym_3042 := by
    rw [AuxStruct101.aux_sym_4392.n_eq]
    exact_mod_cast Nat.ceil_mono h_step_55359
  have hψ : ∀ ν τ j, ((AuxStruct101.ψ ν τ j : ℕ) : ℝ) ≤ AuxStruct101.aux_sym_3042 := fun ν τ j => by
    have e1 : ((AuxStruct101.ψ ν τ j : ℕ) : ℝ) ≤ AuxStruct101.num ν := by exact_mod_cast AuxStruct101.fld_838 ν τ j
    linarith [AuxStruct101.num_le ν]
  have h_step_9688 : ∀ b τ u, 0 ≤ AuxStruct101.aux_sym_7528 b τ u := fun b τ u => by
    unfold aux_sym_2318.aux_sym_7528 aux_sym_8317
    exact Finset.sum_nonneg fun _ _ => aux_le_lem_3623 _ _ _ _
  refine ⟨h_step_14225, h_step_17631, R.fld_1227, R.fld_2320, R.fld_498, fun τ => ?_⟩
  refine le_of_exp_lem_26 (f := R.S k τ) R.fld_1227 ha ?_ ?_ ?_
  · intro u u' h
    rw [h_step_25397] at h
    cases k with
    | inl ν =>
      show aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u =
        aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u'
      exact aux_eq_lem_15988 h_step_6479 R.fld_972 _ _ h
    | inr bi =>
      show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u = aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u'
      unfold AuxNs3715.aux_sym_3124
      exact aux_eq_lem_3362 _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≤ AuxStruct101.aux_sym_3042
      unfold aux_sym_7892
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u ≤ AuxStruct101.aux_sym_3042
      exact (aux_le_lem_6003 _ _ _ _ _ (fun τ u => h_step_9688 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show aux_sym_7892 AuxStruct101.η (fun j => (AuxStruct101.ψ ν τ j : ℝ)) (AuxStruct101.start ν) u ≤ 0
      unfold aux_sym_7892
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (AuxStruct101.start ν : ℝ) * AuxStruct101.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - AuxStruct101.start ν * AuxStruct101.η) / AuxStruct101.η)
          rw [div_lt_iff₀ h_step_6479] at e1
          have e2 := AuxStruct101.aux_sym_10469 ν
          have hz := AuxStruct101.ψ_zero ν τ ⌊(u - AuxStruct101.start ν * AuxStruct101.η) / AuxStruct101.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show aux_sym_4541 R.aux_sym_3124 R.auxDef_5804 AuxStruct101.sc.n (AuxStruct101.aux_sym_7528 bi.1) bi.2 τ u ≤ 0
      unfold AuxNs3715.aux_sym_3124 AuxNs3715.auxDef_5804
      rw [aux_eq_zero_lem_865 _ _ _ _ aux_sym_600 (Real.log_nonneg aux_sym_2439)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end aux_sym_10207.AuxNs1279

