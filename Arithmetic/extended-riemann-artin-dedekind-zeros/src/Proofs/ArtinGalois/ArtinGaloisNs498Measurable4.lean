module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs498

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measurable_prop_lem_4 {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') : Measurable f := by
  have h : f = (fun j : ℤ => f (j * η)) ∘ (fun u => ⌊u / η⌋) := by
    funext u
    show f u = f (⌊u / η⌋ * η)
    exact hf _ _ (by simp [hη.ne'])
  rw [h]
  exact measurable_from_top.comp ((measurable_id.div_const η).floor)

theorem measurable_prop_lem_60 {a₀ η : ℝ} (hη : 0 < η) {f : ℝ → ℝ}
    (hf : ∀ u u', ⌊u / η⌋ = ⌊u' / η⌋ → f u = f u') (d : ℕ) : Measurable (IsLogLtPred a₀ f d) := by
  have hg : Measurable fun μ : ℝ => f (Real.log (a₀ / μ)) :=
    (measurable_prop_lem_4 hη hf).comp (Real.measurable_log.comp (measurable_const.div measurable_id))
  unfold IsLogLtPred
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_const hg)) measurable_const measurable_const

theorem log_eq_of_exp_lem_4 (g : CoreArithmeticNs2422) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {i : ℕ}
    {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) : ⌊Real.log (a₀ / μ) / g.η⌋ = (g.K : ℤ) - i - 1 := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hμ0 : 0 < μ := lt_trans (by positivity) h1
  have hl : Real.log (a₀ / μ) = Real.log g.β + g.K * g.η - Real.log μ := by
    rw [ha, Real.log_div (by positivity) hμ0.ne', Real.log_mul hβ.ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have l1 : Real.log g.β + i * g.η < Real.log μ := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have sqrtNormIntegralDef : Real.log μ ≤ Real.log g.β + (i + 1) * g.η := by
    have := Real.log_le_log hμ0 h2
    rwa [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Int.floor_eq_iff, hl]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; nlinarith
  · rw [div_lt_iff₀ hη]; nlinarith

theorem log_le_of_exp_lem_16 (g : CoreArithmeticNs2422) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {μ : ℝ} (hμ0 : 0 < μ)
    (hoff : ∀ i < g.K, μ ∉ g.absDef_114 i) : Real.log (a₀ / μ) < 0 ∨ g.K * g.η ≤ Real.log (a₀ / μ) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hu0, hu1⟩ := hc
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have ha0 : 0 < a₀ := by rw [ha]; positivity
  have matrix_linear_eq_lem_5150 : Real.exp (Real.log (a₀ / μ)) = a₀ / μ := Real.exp_log (div_pos ha0 hμ0)
  generalize hu : Real.log (a₀ / μ) = u at hu0 hu1 matrix_linear_eq_lem_5150
  have hj1 : (⌊u / g.η⌋₊ : ℝ) ≤ u / g.η := Nat.floor_le (div_nonneg hu0 hη.le)
  have hj2 : u / g.η < ⌊u / g.η⌋₊ + 1 := Nat.lt_floor_add_one _
  have h_step_hyp_45132 : ⌊u / g.η⌋₊ < g.K := by
    rw [Nat.floor_lt (div_nonneg hu0 hη.le), div_lt_iff₀ hη]; exact hu1
  apply hoff (g.K - 1 - ⌊u / g.η⌋₊) (by omega)
  have hμ : μ = g.β * Real.exp (g.K * g.η - u) := by
    rw [Real.exp_sub, ← mul_div_assoc, ← ha, matrix_linear_eq_lem_5150]
    field_simp
  have hcast : ((g.K - 1 - ⌊u / g.η⌋₊ : ℕ) : ℝ) = g.K - 1 - ⌊u / g.η⌋₊ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [le_div_iff₀ hη] at hj1
  rw [div_lt_iff₀ hη] at hj2
  unfold CoreArithmeticNs2422.absDef_114
  rw [hμ, hcast]
  constructor
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hβ
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem artin_galois_le_of_exp_lem_6 (g : CoreArithmeticNs2422) {a₀ : ℝ} (ha : a₀ = g.β * Real.exp (g.K * g.η)) {m : ℕ} {f : ℝ → ℝ}
    (hcell : ∀ u u', ⌊u / g.η⌋ = ⌊u' / g.η⌋ → f u = f u') (hle : ∀ u, f u ≤ m)
    (witt_subspace_eq_zero_lem_174 : ∀ u, u < 0 ∨ g.K * g.η ≤ u → f u ≤ 0) :
    ConvexMeasureNs1910 m (IsLogLtPred a₀ f) ∧ g.CoreArithmeticNs2604 (IsLogLtPred a₀ f) ∧ ∀ d μ, IsLogLtPred a₀ f d μ ≤ 1 := by
  have h1 : ∀ d μ, IsLogLtPred a₀ f d μ ≤ 1 := by
    intro d μ; unfold IsLogLtPred; split_ifs <;> simp
  refine ⟨⟨fun d => measurable_prop_lem_60 g.val_fld_6058 hcell d, ⟨1, h1⟩, ?_, ?_⟩, ⟨?_, ?_⟩, h1⟩
  · intro d μ
    unfold IsLogLtPred
    by_cases h2 : 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ))
    · rw [if_pos h2]; split_ifs <;> simp
    · rw [if_neg h2, if_neg]
      rintro ⟨h3, h4⟩
      exact h2 ⟨h3, by push_cast at h4; linarith⟩
  · intro d hd
    funext μ
    unfold IsLogLtPred
    rw [if_neg]
    · rfl
    rintro ⟨_, h⟩
    have e1 := hle (Real.log (a₀ / μ))
    have e2 : (m : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · intro d i _ μ hμ μ' hμ'
    have hβ := g.val_fld_5168
    have hp : 0 < μ := lt_trans (by positivity) hμ.1
    have hp' : 0 < μ' := lt_trans (by positivity) hμ'.1
    unfold IsLogLtPred
    rw [hcell _ _ ((log_eq_of_exp_lem_4 g ha hμ).trans (log_eq_of_exp_lem_4 g ha hμ').symm)]
    simp [hp, hp']
  · intro d μ hoff
    unfold IsLogLtPred
    rw [if_neg]
    rintro ⟨hp, h⟩
    have e1 := witt_subspace_eq_zero_lem_174 _ (log_le_of_exp_lem_16 g ha hp hoff)
    have e2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

theorem artin_galois_eq_lem_10154 {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / (η / M)⌋ = ⌊u' / (η / M)⌋) : coreArithmeticDef_2130 η ψ s u = coreArithmeticDef_2130 η ψ s u' := by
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
    intro v core_arithmetic_eq_lem_15176
    have artin_galois_eq_lem_4258 : (s : ℝ) ≤ v / η := by rwa [le_div_iff₀ hη]
    have e2 : (v - s * η) / η = v / η - s := by rw [sub_div, mul_div_cancel_right₀ _ hη.ne']
    have matrix_linear_eq_lem_9940 : ⌊v / (η / M)⌋.toNat / M = ⌊v / η⌋₊ := by
      rw [Int.floor_toNat, e1, ← Nat.floor_div_natCast, mul_div_cancel_right₀ _ hM'.ne']
    have matrix_linear_eq_lem_662 := Nat.floor_add_natCast (sub_nonneg.2 artin_galois_eq_lem_4258) s
    rw [sub_add_cancel] at matrix_linear_eq_lem_662
    rw [e2, matrix_linear_eq_lem_9940]
    omega
  unfold coreArithmeticDef_2130
  by_cases hs : (s : ℝ) * η ≤ u
  · have hs' : (s : ℝ) * η ≤ u' := (key u').1 (by rw [← h]; exact (key u).2 hs)
    rw [if_pos hs, if_pos hs', f1 u hs, f1 u' hs', h]
  · have hs' : ¬ (s : ℝ) * η ≤ u' := fun hh => hs ((key u).1 (by rw [h]; exact (key u').2 hh))
    rw [if_neg hs, if_neg hs']

theorem convex_measure_le_lem_1462 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) : 0 ≤ coreArithmeticDef_2130 η (fun j => (ψ j : ℝ)) s u := by
  unfold coreArithmeticDef_2130; split_ifs <;> positivity

theorem artin_galois_eq_lem_2016 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) {u u' : ℝ} (h : ⌊u / η'⌋ = ⌊u' / η'⌋) : IsConvexMeasureLePred58 η' l n F i τ u = IsConvexMeasureLePred58 η' l n F i τ u' := by
  simp only [IsConvexMeasureLePred58, IsWittSubspaceLtPred2, h]

theorem artin_galois_eq_zero_lem_380 {G : Type*} [Group G] [Fintype G] {η' l : ℝ} (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ)
    (τ : G) (hη : 0 < η') (hl : 0 ≤ l) {u : ℝ} (hu : u < 0 ∨ 2 * l ≤ u) : IsConvexMeasureLePred58 η' l n F i τ u = 0 := by
  unfold IsConvexMeasureLePred58
  rcases hu with hu | hu
  · rw [if_neg]
    rintro ⟨h1, -⟩
    have a1 : ⌊u / η'⌋ < 0 := Int.floor_lt.2 (by push_cast; exact div_neg_of_neg_of_pos hu hη)
    have a2 : 0 ≤ ⌈l / η'⌉ := Int.ceil_nonneg (div_nonneg hl hη.le)
    omega
  · split_ifs
    · unfold IsWittSubspaceLtPred2
      rw [if_neg]
      rintro ⟨-, h2⟩
      have e1 := Int.lt_floor_add_one (u / η')
      rw [div_lt_iff₀ hη] at e1
      linarith
    · rfl

theorem artin_galois_le_lem_2100 {G : Type*} [Group G] [Fintype G] (η' l : ℝ) (n : ℕ) {F : G → ℝ → ℝ} (i : ℕ) (τ : G)
    (hF : ∀ τ u, 0 ≤ F τ u) (u : ℝ) : IsConvexMeasureLePred58 η' l n F i τ u ≤ n := by
  unfold IsConvexMeasureLePred58 IsWittSubspaceLtPred2
  split_ifs
  all_goals first
    | positivity
    | linarith [hF τ (⌊u / η'⌋ * η' - l), le_max_left (F τ (⌊u / η'⌋ * η' - l)) (F τ ((⌊u / η'⌋ + 1) * η' - l))]

theorem core_arithmetic_prop_of_prime_lem_8 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
      (∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k))) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨3, fun ArtinGaloisNs846 R hx k => ?_⟩⟩
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have h_log_hyp_534 : 1 ≤ Real.log ArtinGaloisNs846.x := by
    rw [Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h_lt_hyp_260 : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have hM : (0 : ℝ) < R.M₀ := by exact_mod_cast R.val_fld_2190
  have val_fld_128 : 0 < ArtinGaloisNs846.η / R.M₀ := div_pos h_lt_hyp_260 hM
  have IsConvexMeasureExistsPred82 : 0 < R.Z := by linarith [R.prop_fld_1142]
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos IsConvexMeasureExistsPred82 _) R.prop_fld_1728
  have h_step_hyp_28744 : R.val_fld_2746.η = ArtinGaloisNs846.η / R.M₀ := R.prop_fld_1456
  have hK : (R.val_fld_2746.K : ℝ) * R.val_fld_2746.η = R.val_fld_4000 * (ArtinGaloisNs846.η / R.M₀) + Real.log ArtinGaloisNs846.x := by
    rw [R.prop_fld_160, h_step_hyp_28744, ← ArtinGaloisNs846.matrix_linear_eq_lem_10742]; push_cast; field_simp
  have ha : ArtinGaloisNs846.a₀ = R.val_fld_2746.β * Real.exp (R.val_fld_2746.K * R.val_fld_2746.η) := by
    show ArtinGaloisNs846.h * ArtinGaloisNs846.x = _
    rw [hK, R.exp_eq_fld, mul_assoc, ← Real.exp_add,
      show -(↑R.val_fld_4000 * (ArtinGaloisNs846.η / ↑R.M₀)) + (↑R.val_fld_4000 * (ArtinGaloisNs846.η / ↑R.M₀) + Real.log ArtinGaloisNs846.x) = Real.log ArtinGaloisNs846.x by ring,
      Real.exp_log hx0]
  have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_ne_zero_hyp_1294 : 2 * Real.log R.q₀ ≤ R.val_fld_2746.K * R.val_fld_2746.η := by
    have hβ := R.val_fld_2746.val_fld_5168
    have e1 : R.val_fld_2746.β * (R.q₀ : ℝ) ^ 2 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x := by
      have := R.prop_fld_868; rwa [le_div_iff₀ (by positivity)] at this
    have e2 : (R.q₀ : ℝ) ^ 2 ≤ Real.exp (R.val_fld_2746.K * R.val_fld_2746.η) := by
      have matrix_linear_eq_lem_9940 : ArtinGaloisNs846.h * ArtinGaloisNs846.x = R.val_fld_2746.β * Real.exp (R.val_fld_2746.K * R.val_fld_2746.η) := ha
      rw [matrix_linear_eq_lem_9940] at e1
      exact le_of_mul_le_mul_left e1 hβ
    have := Real.log_le_log (by positivity) e2
    rw [Real.log_pow, Real.log_exp] at this
    push_cast at this
    linarith
  have hKs : 0 ≤ (R.val_fld_4000 : ℝ) * (ArtinGaloisNs846.η / R.M₀) := by positivity
  have h_le_hyp_15230 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 ≤ Real.log ArtinGaloisNs846.x ^ 2 := one_le_pow₀ h_log_hyp_534
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hx0.le
    linarith
  have h_log_le_hyp_112 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) := Nat.le_ceil _
  have h_le_hyp_3894 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := Nat.ceil_pos.2 (lt_of_lt_of_le hx0 h_le_hyp_15230)
  have h_step_hyp_36490 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (3 : ℝ) := by
    have hl : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h0 : 0 ≤ Real.log ArtinGaloisNs846.x := by linarith
    nlinarith [mul_le_mul hl hl h0 hx0.le]
  have h_step_hyp_54742 : ArtinGaloisNs846.x ^ (3 : ℝ) ≤ R.Z := by
    have e1 : ArtinGaloisNs846.x ^ (3 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [R.prop_fld_306])
    have e2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ polynomial_rings_eq_lem_1442
    have matrix_linear_eq_lem_9940 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by positivity
    nlinarith [R.card_le_fld_14]
  have h_le_hyp_4892 : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.sc'.n := by
    rw [R.n'_eq]; exact Nat.ceil_mono (by linarith)
  have hn : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]
    exact_mod_cast Nat.ceil_mono h_le_hyp_15230
  have hψ : ∀ ν τ j, ((ArtinGaloisNs846.ψ ν τ j : ℕ) : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := fun ν τ j => by
    have e1 : ((ArtinGaloisNs846.ψ ν τ j : ℕ) : ℝ) ≤ ArtinGaloisNs846.num ν := by exact_mod_cast ArtinGaloisNs846.prop_fld_628 ν τ j
    linarith [ArtinGaloisNs846.num_le ν]
  have h_step_hyp_11026 : ∀ b τ u, 0 ≤ ArtinGaloisNs846.CoreArithmeticNs2796 b τ u := fun b τ u => by
    unfold ArtinGaloisNs692.CoreArithmeticNs2796 artinGaloisDef_1222
    exact Finset.sum_nonneg fun _ _ => convex_measure_le_lem_1462 _ _ _ _
  refine ⟨h_le_hyp_3894, h_le_hyp_4892, R.val_fld_2746, R.val_fld_5282, R.prop_fld_378, fun τ => ?_⟩
  refine artin_galois_le_of_exp_lem_6 (f := R.S k τ) R.val_fld_2746 ha ?_ ?_ ?_
  · intro u u' h
    rw [h_step_hyp_28744] at h
    cases k with
    | inl ν =>
      show coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u =
        coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u'
      exact artin_galois_eq_lem_10154 h_lt_hyp_260 R.val_fld_2190 _ _ h
    | inr bi =>
      show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u = IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u'
      unfold ArtinGaloisNs1672.coreArithmeticDef_826
      exact artin_galois_eq_lem_2016 _ _ _ _ _ _ h
  · intro u
    cases k with
    | inl ν =>
      show coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106
      unfold coreArithmeticDef_2130
      split_ifs
      · exact hψ _ _ _
      · positivity
    | inr bi =>
      show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106
      exact (artin_galois_le_lem_2100 _ _ _ _ _ (fun τ u => h_step_hyp_11026 _ τ u) u).trans hn
  · intro u hu
    rw [hK] at hu
    cases k with
    | inl ν =>
      show coreArithmeticDef_2130 ArtinGaloisNs846.η (fun j => (ArtinGaloisNs846.ψ ν τ j : ℝ)) (ArtinGaloisNs846.start ν) u ≤ 0
      unfold coreArithmeticDef_2130
      split_ifs with hs
      · rcases hu with hu | hu
        · have : 0 ≤ (ArtinGaloisNs846.start ν : ℝ) * ArtinGaloisNs846.η := by positivity
          linarith
        · have e1 := Nat.lt_floor_add_one ((u - ArtinGaloisNs846.start ν * ArtinGaloisNs846.η) / ArtinGaloisNs846.η)
          rw [div_lt_iff₀ h_lt_hyp_260] at e1
          have e2 := ArtinGaloisNs846.abelian_heights_le_lem_1134 ν
          have hz := ArtinGaloisNs846.ψ_zero ν τ ⌊(u - ArtinGaloisNs846.start ν * ArtinGaloisNs846.η) / ArtinGaloisNs846.η⌋₊ (by linarith)
          simp [hz]
      · exact le_rfl
    | inr bi =>
      show IsConvexMeasureLePred58 R.coreArithmeticDef_826 R.schemeSchemeDef_22 ArtinGaloisNs846.sc.n (ArtinGaloisNs846.CoreArithmeticNs2796 bi.1) bi.2 τ u ≤ 0
      unfold ArtinGaloisNs1672.coreArithmeticDef_826 ArtinGaloisNs1672.schemeSchemeDef_22
      rw [artin_galois_eq_zero_lem_380 _ _ _ _ val_fld_128 (Real.log_nonneg polynomial_rings_eq_lem_1442)]
      rcases hu with hu | hu
      · exact Or.inl hu
      · right
        show 2 * Real.log R.q₀ ≤ u
        linarith

end ArtinDedekindLSeries.ArtinGaloisNs498

