module

public import Proofs.Scheme.MeasureSchemeGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

theorem aux_lem_20776 (F : E.AuxNs1635) (j : ℕ) : aux_sym_4209.aux_sym_7508 E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hη : 0 < E.g.η := E.g.fld_2681
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_51935 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have aux_sym_5024 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.aux_sym_5068 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le aux_sym_5024
  have h_step_5380 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.aux_sym_2839 n).trans (F.fld_1136 n)
  have h_step_41141 : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.aux_sym_2084 t → μ ∈ E.g.aux_sym_2084 t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have h_step_2030 : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.aux_sym_2084 t → (μ ∈ E.aux_sym_3794 F.i ↔ t ∈ E.aux_decl_89 F.i) := by
    intro t μ hμ
    simp only [aux_sym_10207.AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (h_step_41141 _ _ _ hμ' hμ) (h_step_41141 _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.aux_sym_8422, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.aux_sym_5094
  have h_step_25965 : ∀ t ∈ E.aux_decl_89 F.i, t < E.g.K := by
    intro t ht
    simp only [aux_sym_10207.AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.aux_sym_3794 F.i) := by
    unfold aux_sym_10207.AuxNs3964.aux_sym_3794
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.aux_sym_3794 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold aux_sym_10207.AuxNs3964.AuxNs1635.e aux_sym_10207.AuxNs3964.algHomIndicatorDef
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_step_51935).mpr (h_step_5380 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.fld_223 _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.aux_decl_89 F.i
      · rw [Set.indicator_of_mem ((h_step_2030 t μ hμ).mpr h1), Set.indicator_of_mem ((h_step_2030 t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((h_step_2030 t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((h_step_2030 t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.aux_sym_3794 F.i := by
        intro h
        simp only [aux_sym_10207.AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (h_step_25965 t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_step_51935).mpr (h_step_5380 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem aux_eq_zero_lem_27 (F : E.AuxNs1635) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.fld_223 _ (by omega)
  simp [aux_sym_10207.AuxNs3964.AuxNs1635.e, aux_sym_10207.AuxNs3964.algHomIndicatorDef, this]

theorem aux_lem_22489 (F : E.AuxNs1635) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hβ : 0 < E.g.β := E.g.fld_2271
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_51935 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have aux_sym_5024 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.aux_sym_5068 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le aux_sym_5024
  simp only [aux_sym_10207.AuxNs3964.AuxNs1635.e, aux_sym_10207.AuxNs3964.algHomIndicatorDef, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) h_step_51935.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem eq_of_alg_hom_lem_179 (F : E.AuxNs1635) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [aux_sym_10207.AuxNs3964.AuxNs1635.e, aux_sym_10207.AuxNs3964.algHomIndicatorDef, h]

theorem aux_le_lem_3817 (F : E.AuxNs1635) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.expDef_32 F.i ≤ μ ∧ μ ≤ expDef_34 E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hβ : 0 < E.g.β := E.g.fld_2271
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_51935 : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have aux_sym_5024 : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.aux_sym_5068 n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le aux_sym_5024
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.fld_223 (n + F.r) (by omega)] at h1
    exact h1
  simp only [aux_sym_10207.AuxNs3964.AuxNs1635.e, aux_sym_10207.AuxNs3964.algHomIndicatorDef, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.aux_sym_3794 F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) h_step_51935.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) h_step_51935.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have aux_sym_8036 : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.expDef_32 F.i := by
      rcases F.aux_sym_5068 (m + k) with h0 | h0
      · exact absurd h0 aux_sym_8036
      · exact h0
    simp only [aux_sym_10207.AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [aux_sym_10207.AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.fld_2681
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have aux_sym_514 : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have aux_sym_8976 : E.expDef_32 F.i ≤ μ := by
      have : E.expDef_32 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold aux_sym_10207.AuxNs3964.expDef_32; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ expDef_34 E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ expDef_34 E F.i := by
        unfold expDef_34; gcongr
      linarith [hμt.2]
    have h_step_23329 : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨h_step_23329.trans h1, h2.trans aux_sym_8976, aux_sym_8976, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem aux_sym_6851 (F : E.AuxNs1635) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.expDef_32 F.i ∧ E.expDef_32 F.i ≤ expDef_34 E F.i ∧ expDef_34 E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      expDef_34 E F.i / E.expDef_32 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hη : 0 < E.g.η := E.g.fld_2681
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hN : 2 ≤ E.N₁ := E.fld_1473
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.aux_sym_8422, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.aux_sym_5094
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have aux_sym_514 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have h_step_54050 : 0 < E.expDef_32 F.i := by unfold aux_sym_10207.AuxNs3964.expDef_32; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold aux_sym_10207.AuxNs3964.expDef_32
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold aux_sym_10207.AuxNs3964.expDef_32 expDef_34
    gcongr
  · unfold expDef_34
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.aux_sym_4968
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ h_step_54050]
    have aux_sym_4200 : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.aux_sym_10850
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.fld_1624
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold aux_sym_10207.AuxNs3964.expDef_32 expDef_34
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs1879

end
