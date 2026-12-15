module

public import Proofs.ArtinGalois.ArtinGaloisNs776Spec

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem convex_measure_le_lem_2688 (F : E.ArtinGaloisNs662) (j : ℕ) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hη : 0 < E.g.η := E.g.val_fld_6058
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1938 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have core_arithmetic_exists_lem_630 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.prop_fld_1046 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le core_arithmetic_exists_lem_630
  have h_norm_le_hyp_12 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.witt_subspace_le_lem_304 n).trans (F.prop_fld_866 n)
  have h_eq_hyp_7156 : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.absDef_114 t → μ ∈ E.g.absDef_114 t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have h_eq_hyp_322 : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.absDef_114 t → (μ ∈ E.artinGaloisDef_566 F.i ↔ t ∈ E.card_le_lem_4 F.i) := by
    intro t μ hμ
    simp only [ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (h_eq_hyp_7156 _ _ _ hμ' hμ) (h_eq_hyp_7156 _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.matrix_linear_eq_lem_10742, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.finrank_lt_of_prime_lem_2
  have h_lt_hyp_1042 : ∀ t ∈ E.card_le_lem_4 F.i, t < E.g.K := by
    intro t ht
    simp only [ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.artinGaloisDef_566 F.i) := by
    unfold ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_566
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.artinGaloisDef_566 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs662.e ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_76
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_hyp_1938).mpr (h_norm_le_hyp_12 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.prop_fld_196 _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.card_le_lem_4 F.i
      · rw [Set.indicator_of_mem ((h_eq_hyp_322 t μ hμ).mpr h1), Set.indicator_of_mem ((h_eq_hyp_322 t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((h_eq_hyp_322 t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((h_eq_hyp_322 t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.artinGaloisDef_566 F.i := by
        intro h
        simp only [ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (h_lt_hyp_1042 t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_hyp_1938).mpr (h_norm_le_hyp_12 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem convex_measure_eq_zero_lem_30 (F : E.ArtinGaloisNs662) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.prop_fld_196 _ (by omega)
  simp [ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs662.e, ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_76, this]

theorem convex_measure_le_lem_2940 (F : E.ArtinGaloisNs662) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1938 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have core_arithmetic_exists_lem_630 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.prop_fld_1046 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le core_arithmetic_exists_lem_630
  simp only [ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs662.e, ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_76, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) h_ne_zero_hyp_1938.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem convex_measure_ne_zero_lem_130 (F : E.ArtinGaloisNs662) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs662.e, ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_76, h]

theorem convex_measure_le_lem_1548 (F : E.ArtinGaloisNs662) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.expDef_24 F.i ≤ μ ∧ μ ≤ IsExpLePred12 E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1938 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have core_arithmetic_exists_lem_630 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.prop_fld_1046 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le core_arithmetic_exists_lem_630
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.prop_fld_196 (n + F.r) (by omega)] at h1
    exact h1
  simp only [ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs662.e, ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_76, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.artinGaloisDef_566 F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) h_ne_zero_hyp_1938.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) h_ne_zero_hyp_1938.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have coeff_ne_zero_of_val_lem : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.expDef_24 F.i := by
      rcases F.prop_fld_1046 (m + k) with h0 | h0
      · exact absurd h0 coeff_ne_zero_of_val_lem
      · exact h0
    simp only [ArtinDedekindLSeries.SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [ArtinDedekindLSeries.SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.val_fld_6058
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have norm_le_lem_26 : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : E.expDef_24 F.i ≤ μ := by
      have : E.expDef_24 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold ArtinDedekindLSeries.SchemesCurvesNs564.expDef_24; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ IsExpLePred12 E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ IsExpLePred12 E F.i := by
        unfold IsExpLePred12; gcongr
      linarith [hμt.2]
    have h_step_hyp_26376 : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨h_step_hyp_26376.trans h1, h2.trans polynomial_rings_le_of_mvpoly_poly_lem_152, polynomial_rings_le_of_mvpoly_poly_lem_152, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem contNormDef (F : E.ArtinGaloisNs662) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.expDef_24 F.i ∧ E.expDef_24 F.i ≤ IsExpLePred12 E F.i ∧ IsExpLePred12 E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      IsExpLePred12 E F.i / E.expDef_24 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hη : 0 < E.g.η := E.g.val_fld_6058
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hN : 2 ≤ E.N₁ := E.prop_fld_1156
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.matrix_linear_eq_lem_10742, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.finrank_lt_of_prime_lem_2
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have norm_le_lem_26 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have h_lt_hyp_2204 : 0 < E.expDef_24 F.i := by unfold ArtinDedekindLSeries.SchemesCurvesNs564.expDef_24; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ArtinDedekindLSeries.SchemesCurvesNs564.expDef_24
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold ArtinDedekindLSeries.SchemesCurvesNs564.expDef_24 IsExpLePred12
    gcongr
  · unfold IsExpLePred12
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.exp_le_of_log_lem_10
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ h_lt_hyp_2204]
    have matrix_linear_eq_lem_5150 : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.prop_fld_1272
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold ArtinDedekindLSeries.SchemesCurvesNs564.expDef_24 IsExpLePred12
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
