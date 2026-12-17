module

public import Proofs.Measure.MeasurableMeasureIntegrable98
import Proofs.General.AuxLeLemmas161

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
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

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
  · exact (aux_le_lem_1845 ht hμ).imp_right le_of_lt

theorem aux_eq_lem_2527 (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    auxDef_10748 p t μ = μ * (p : ℝ) ^ n := by
  rw [auxDef_10748, ite_eq_right ht.ne', AuxNs507.aux_lem_392 aux_lt_lem_633 hμ (AuxNs507.aux_sym_208 aux_lt_lem_633 ht hμ) h]

theorem aux_eq_lem_1307 (ht : 0 < t) (hμ : 0 < μ) : auxDef_10748 p (auxDef_10748 p t μ) μ = auxDef_10748 p t μ := by
  have hc := ht.trans_le (aux_le_lem_1845 (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, auxDef_10748 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact aux_eq_lem_2527 hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc aux_lt_lem_633⟩

theorem aux_sym_2582 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    auxDef_10748 p t' μ = auxDef_10748 p t μ ∨ auxDef_10748 p t' μ = p * auxDef_10748 p t μ := by
  have hw := aux_le_lem_1845 (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (aux_lt_lem_633 (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, auxDef_10748 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (aux_eq_lem_2527 (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((aux_eq_lem_2527 (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : aux_sym_4209 (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem aux_sym_5639 : (γ.1 μ : ℝ) ≤ auxDef_10748 p (γ.1 μ) μ ∧ auxDef_10748 p (γ.1 μ) μ ≤ p * γ.1 μ :=
  aux_le_lem_2532 (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem aux_eq_lem_144 : (γ.aux_sym_145.1 μ : ℝ) = auxDef_10748 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (aux_sym_5639 γ hμ).1)

theorem aux_le_lem_79 : γ.1 μ ≤ γ.aux_sym_145.1 μ :=
  NNReal.coe_le_coe.1 ((aux_sym_5639 γ hμ).1.trans_eq (aux_eq_lem_144 γ hμ).symm)

theorem aux_le_lem_28 : γ.aux_sym_145.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [aux_eq_lem_144 γ hμ] using (aux_sym_5639 γ hμ).2

theorem aux_eq_zero_lem_1099 : γ.aux_sym_145.1 μ = 0 ∨ ∃ n : ℤ, γ.aux_sym_145.1 μ = μ * (p : ℝ) ^ n := by
  have e := aux_eq_lem_144 γ hμ
  unfold auxDef_10748 at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem aux_eq_lem_16507 : (γ.auxDef_13334.1 μ : ℝ) = max (auxDef_10748 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.aux_sym_145.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, aux_eq_lem_144 γ hμ]
  congr 1; push_cast; ring

theorem aux_eq_lem_3868 : (γ.primeDef_69.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.aux_sym_145.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, aux_eq_lem_144 γ hμ]
  congr 1; push_cast; ring

theorem aux_eq_lem_16308 : (γ.primeDef_69.1 μ - γ.auxDef_13334.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ := by
  rw [aux_eq_lem_3868 γ hμ, aux_eq_lem_16507 γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem aux_eq_zero_lem_415 (μ : ℝ) : γ.primeDef_69.1 μ * γ.auxDef_13334.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.aux_sym_145.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem aux_eq_lem_4340 :
    (γ.auxDef_13334.1 μ + γ.primeDef_69.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.primeDef_69.1 μ * γ.auxDef_13334.1 μ : ℝ) = 0 := by exact_mod_cast aux_eq_zero_lem_415 γ μ
  rw [← aux_eq_lem_16308 γ hμ]
  linear_combination 4 * h

theorem aux_decl_453 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.auxDef_13334.1 μ = 2 * γ.aux_sym_145.1 μ + 2 * γ.primeDef_69.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [aux_eq_lem_16308 γ hμ, aux_eq_lem_144 γ hμ]

omit hμ in
theorem nnreal_le_lem_72 (μ : ℝ) : 2 * γ.auxDef_13334.1 μ ≤ ((p : ℝ≥0) + 2) * γ.aux_sym_145.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem nnreal_le_lem_8 : 2 * γ.primeDef_69.1 μ ≤ ((p : ℝ≥0) + 2) * γ.aux_sym_145.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [aux_eq_lem_3868 γ hμ, aux_eq_lem_144 γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (aux_sym_5639 γ hμ).1
  split_ifs <;> nlinarith [(aux_sym_5639 γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end aux_sym_4249.aux_sym_1256.aux_sym_4209
