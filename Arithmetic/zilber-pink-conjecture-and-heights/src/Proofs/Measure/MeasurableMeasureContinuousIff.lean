module
public import Proofs.Finset.ExpLogFinsetDefs
public import Proofs.Finset.FinsetSum30

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs5281

theorem aux_iff_lem_1605 {F : ℤ → ℝ} {lo b c hi : ℤ} (hbc : b < c) (h_step_34581 : c ≤ hi)
    (h_step_16909 : ∀ t, t < lo → F t = 0) (h_step_32390 : ∀ t, hi ≤ t → F t = 0) (h1 : ∀ t, b ≤ t → t < c → F t = 1)
    (hmono : MonotoneOn F (Set.Iic (c - 1))) (hanti : AntitoneOn F (Set.Ici b)) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ∃ p q : ℤ, lo ≤ p ∧ p ≤ b ∧ c ≤ q ∧ q ≤ hi ∧ ∀ t, (y ≤ F t ↔ p ≤ t ∧ t < q) := by
  classical
  have h_step_9688 : y ≤ F b := by rw [h1 b le_rfl hbc]; exact hy1
  have h_step_26090 : F hi < y := by rw [h_step_32390 hi le_rfl]; exact hy
  obtain ⟨p, hp, h_step_15087⟩ := Int.exists_least_of_bdd (P := fun z => y ≤ F z)
    ⟨lo, fun z hz => by
      by_contra hh
      push Not at hh
      have := h_step_16909 z hh
      linarith⟩ ⟨b, h_step_9688⟩
  obtain ⟨q, hq, h_step_16075⟩ := Int.exists_least_of_bdd (P := fun z => b ≤ z ∧ F z < y)
    ⟨b, fun z hz => hz.1⟩ ⟨hi, by omega, h_step_26090⟩
  have hpb : p ≤ b := h_step_15087 b h_step_9688
  have h_step_47442 : lo ≤ p := by
    by_contra hh
    push Not at hh
    have := h_step_16909 p hh
    linarith
  have h_step_9736 : c ≤ q := by
    by_contra hh
    push Not at hh
    have := h1 q hq.1 hh
    linarith [hq.2]
  have h_step_31836 : q ≤ hi := h_step_16075 hi ⟨by omega, h_step_26090⟩
  refine ⟨p, q, h_step_47442, hpb, h_step_9736, h_step_31836, fun t => ⟨fun ht => ⟨h_step_15087 t ht, ?_⟩, fun ht => ?_⟩⟩
  · by_contra hh
    push Not at hh
    have := hanti (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 (le_trans hq.1 hh)) hh
    linarith [hq.2]
  · by_cases aux_sym_8993 : t ≤ b
    · have := hmono (Set.mem_Iic.2 (by omega : p ≤ c - 1)) (Set.mem_Iic.2 (by omega : t ≤ c - 1)) ht.1
      linarith
    · push Not at aux_sym_8993
      by_contra hh
      push Not at hh
      have := h_step_16075 t ⟨aux_sym_8993.le, hh⟩
      omega

theorem exp_log_le_lem_89 {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have hu0 : 0 < u := lt_of_lt_of_le hβ hu
  have hx : 0 ≤ Real.log (u / β) / η :=
    div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le
  have h1 := Nat.le_ceil (Real.log (u / β) / η)
  have h2 := Nat.ceil_lt_add_one hx
  set i := ⌈Real.log (u / β) / η⌉₊
  have e1 : Real.log (u / β) ≤ i * η := by rwa [div_le_iff₀ hη] at h1
  have e2 : (i : ℝ) * η < Real.log (u / β) + η := by
    have := mul_lt_mul_of_pos_right h2 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  constructor
  · have := Real.exp_le_exp.2 e1
    rw [Real.exp_log (div_pos hu0 hβ), div_le_iff₀ hβ] at this
    linarith
  · have := Real.exp_lt_exp.2 e2
    rw [Real.exp_add, Real.exp_log (div_pos hu0 hβ)] at this
    calc β * Real.exp (i * η) < β * (u / β * Real.exp η) := mul_lt_mul_of_pos_left this hβ
      _ = u * Real.exp η := by field_simp

theorem log_le_of_exp_lem_7 {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (aux_sym_6589 : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * Real.exp (K * η)) : ⌈Real.log (v / β) / η⌉₊ ≤ K := by
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hη, Real.log_le_iff_le_exp (div_pos aux_sym_6589 hβ), div_le_iff₀ hβ]
  linarith

theorem log_le_lem_849 {β u v η : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) (hη : 0 < η) :
    ⌈Real.log (u / β) / η⌉₊ ≤ ⌈Real.log (v / β) / η⌉₊ :=
  Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hu hβ) (div_le_div_of_nonneg_right huv hβ.le)) hη.le)

theorem measurable_lem_115 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logDef_107 e η h β j₁ j₂) := by
  unfold logDef_107
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (finsetSumDef_141 e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

theorem continuous_lem_146 (A α : ℕ) : Continuous (aux_decl_55 A α) := by
  unfold aux_decl_55
  fun_prop

theorem aux_le_lem_4792 (A α : ℕ) (x : ℝ) : aux_decl_55 A α x ≤ 1 := min_le_left _ _

theorem aux_eq_zero_lem_1044 (A k : ℕ) : aux_decl_55 A k 0 = 0 := by
  unfold aux_decl_55
  rw [mul_zero, zero_sub, max_eq_right (by simp : -(k : ℝ) ≤ 0)]
  simp

theorem aux_lem_10606 (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  rw [Set.indicator_apply]
  simp only [Set.mem_Icc]
  split_ifs <;> simp

end AuxNs5281
end aux_sym_9833
