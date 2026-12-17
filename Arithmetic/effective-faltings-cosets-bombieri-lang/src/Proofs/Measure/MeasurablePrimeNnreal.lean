module

public import Proofs.Measure.MeasurableMeasureIntegrable20
import Proofs.General.AuxLeLemmas2

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_4209
variable {p : ℕ}

theorem measurable_indicator_lem_3 (γ : aux_sym_4209 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : aux_sym_4209 (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : aux_sym_4209 (p := p) := ⟨_, measurable_indicator_lem_3 γ hA⟩
theorem measurable_lem_106 : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def aux_decl_6 : aux_sym_4209 (p := p) := ⟨_, measurable_lem_106⟩
def aux_sym_205 (γ : aux_sym_4209 (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurable_lem_164 (γ : aux_sym_4209 (p := p)) (n : ℤ) : MeasurableSet (γ.aux_sym_205 n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem aux_lt_lem_633 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem aux_le_lem_1845 (ht : 0 < t) (hμ : 0 < μ) : t ≤ auxDef_10748 p t μ ∧ auxDef_10748 p t μ < p * t := by
  rw [auxDef_10748, ite_eq_right ht.ne']
  exact AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ
theorem aux_le_lem_2532 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ auxDef_10748 p t μ ∧ auxDef_10748 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [auxDef_10748]
  · exact ⟨(aux_le_lem_1845 ht hμ).1, (aux_le_lem_1845 ht hμ).2.le⟩
theorem aux_eq_lem_2527 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    auxDef_10748 p t μ = μ * (p : ℝ) ^ n := by
  rw [auxDef_10748, ite_eq_right ht.ne', AuxNs507.aux_lem_392 aux_lt_lem_633 hμ (AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ) h]
theorem aux_eq_lem_1307 (ht : 0 < t) (hμ : 0 < μ) : auxDef_10748 p (auxDef_10748 p t μ) μ = auxDef_10748 p t μ := by
  have h := ht.trans_le (aux_le_lem_1845 (p := p) ht hμ).1
  rw [auxDef_10748, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [auxDef_10748]
  rw [ite_eq_right ht.ne']
  exact aux_eq_lem_2527 h hμ ⟨le_rfl, lt_mul_of_one_lt_left h aux_lt_lem_633⟩
theorem aux_sym_2582 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    auxDef_10748 p t' μ = auxDef_10748 p t μ ∨ auxDef_10748 p t' μ = p * auxDef_10748 p t μ := by
  have hp := aux_lt_lem_633 (p := p)
  obtain ⟨h₁, h₂⟩ := aux_le_lem_1845 (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, auxDef_10748 p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (aux_eq_lem_2527 (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((aux_eq_lem_2527 (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : aux_sym_4209 (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem aux_eq_lem_144 : (γ.aux_sym_145.1 μ : ℝ) = auxDef_10748 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (aux_le_lem_2532 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem aux_le_lem_79 : γ.1 μ ≤ γ.aux_sym_145.1 μ := by
  rw [← NNReal.coe_le_coe, γ.aux_eq_lem_144 hμ]
  exact (aux_le_lem_2532 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem aux_le_lem_28 : γ.aux_sym_145.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.aux_eq_lem_144 hμ]
  exact (aux_le_lem_2532 (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem aux_eq_zero_lem_1099 : γ.aux_sym_145.1 μ = 0 ∨ ∃ n : ℤ, γ.aux_sym_145.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.aux_eq_lem_144 hμ, auxDef_10748]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem aux_eq_lem_16507 : (γ.auxDef_13334.1 μ : ℝ) = max (auxDef_10748 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.aux_eq_lem_144 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem aux_eq_lem_3868 : (γ.primeDef_69.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ) 0 := by
  rw [← γ.aux_eq_lem_144 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem aux_eq_lem_16308 : (γ.primeDef_69.1 μ - γ.auxDef_13334.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ := by
  rw [γ.aux_eq_lem_3868 hμ, γ.aux_eq_lem_16507 hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem aux_eq_zero_lem_415 (μ : ℝ) : γ.primeDef_69.1 μ * γ.auxDef_13334.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.aux_sym_145.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem aux_eq_lem_4340 : (γ.auxDef_13334.1 μ + γ.primeDef_69.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.primeDef_69.1 μ * γ.auxDef_13334.1 μ : ℝ) = 0 := by exact_mod_cast γ.aux_eq_zero_lem_415 μ
  rw [← γ.aux_eq_lem_16308 hμ]
  linarith
theorem aux_decl_453 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.auxDef_13334.1 μ = 2 * γ.aux_sym_145.1 μ + 2 * γ.primeDef_69.1 μ := by
  have h := γ.aux_eq_lem_16308 hμ
  rw [← γ.aux_eq_lem_144 hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem nnreal_le_lem_72 (μ : ℝ) : 2 * γ.auxDef_13334.1 μ ≤ ((p : ℝ≥0) + 2) * γ.aux_sym_145.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem nnreal_le_lem_8 : 2 * γ.primeDef_69.1 μ ≤ ((p : ℝ≥0) + 2) * γ.aux_sym_145.1 μ :=
  calc 2 * γ.primeDef_69.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.aux_le_lem_79 hμ)

end aux_sym_4249.aux_sym_1256.aux_sym_4209
