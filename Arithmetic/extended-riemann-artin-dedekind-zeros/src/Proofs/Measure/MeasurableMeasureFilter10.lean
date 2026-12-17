module

public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureZmodPrime88

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasurableMeasureNs29

open aux_sym_9833

def expDef_81 (g : aux_sym_6503) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem aux_iff_lem_964 {g : aux_sym_6503} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    μ ∈ expDef_81 g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold aux_sym_6503.aux_sym_2084 at hμ
  unfold expDef_81
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.fld_2271
  have hη := g.fld_2681
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem finset_i_union_mem_lem_2 (g : aux_sym_6503) (lo L : ℕ) :
    expDef_81 g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.aux_sym_2084 k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold expDef_81 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold expDef_81 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases h_step_15917 : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, h_step_15917⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold aux_sym_6503.aux_sym_2084
      refine ⟨lt_of_not_ge h_step_15917, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem measurable_lem_84 (g : aux_sym_6503) (lo hi : ℕ) : MeasurableSet (expDef_81 g lo hi) := measurableSet_Ioc

theorem aux_lem_15404 {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    AuxNs5949 m (Cone.auxDef_5939 m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.auxDef_5939
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.auxDef_5939
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.auxDef_5939
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.auxDef_5939
    rw [if_neg (by omega)]

theorem nnreal_indicator_le_lem_2 (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.auxDef_5939 m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.auxDef_5939
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem nnreal_indicator_lem_3 (g : aux_sym_6503) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.AuxNs4445 (Cone.auxDef_5939 m ((expDef_81 g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.auxDef_5939
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((aux_iff_lem_964 hμ).2 h), Set.indicator_of_mem ((aux_iff_lem_964 hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((aux_iff_lem_964 hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((aux_iff_lem_964 hμ').1 h'))]
    · rfl
  · unfold Cone.auxDef_5939
    split_ifs
    · apply Set.indicator_of_notMem
      intro aux_sym_7472
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := finset_i_union_mem_lem_2 g lo L aux_sym_7472
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end aux_sym_10207.Filter.MeasurableMeasureNs29
