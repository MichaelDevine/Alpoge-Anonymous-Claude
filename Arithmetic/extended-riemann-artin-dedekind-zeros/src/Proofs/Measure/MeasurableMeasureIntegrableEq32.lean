module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureIntegrable70

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5495
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasurableMeasureNs74

theorem aux_eq_lem_7828 (g : aux_sym_6503) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (ht : μ ∈ g.aux_sym_2084 t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → False := by
    intro a b hab ha hb
    have h_step_45814 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h_step_45814
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.fld_2681.le)) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem aux_lt_lem_861 (E : AuxNs3964 L) {j t : ℕ} (hj : j < E.aux_sym_7328) (ht : t ∈ E.aux_decl_89 j) : t < E.g.K := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
  rw [E.aux_sym_8422]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.aux_sym_7328 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem aux_lem_20488 (E : AuxNs3964 L) {j j' t : ℕ} (h : t ∈ E.aux_decl_89 j) (h' : t ∈ E.aux_decl_89 j') : j = j' := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem aux_iff_lem_226 (E : AuxNs3964 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.aux_sym_2084 i) :
    μ ∈ E.aux_sym_3794 j ↔ i ∈ E.aux_decl_89 j := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [aux_eq_lem_7828 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem aux_eq_lem_14158 (E : AuxNs3964 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.aux_sym_3794 j) (h' : μ ∈ E.aux_sym_3794 j') : j = j' := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_step_39071⟩ := h'
  rw [aux_eq_lem_7828 E.g hμt h_step_39071] at ht
  exact aux_lem_20488 E ht ht'

theorem measurable_lem_29 (E : AuxNs3964 L) (j : ℕ) : MeasurableSet (E.aux_sym_3794 j) := by
  unfold AuxNs3964.aux_sym_3794
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem lt_of_alg_hom_lem_14 (E : AuxNs3964 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.algHomDef_114 σ r τ j k =
      if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem mem_of_alg_hom_lem_38 (E : AuxNs3964 L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.aux_sym_7328) (ht : E.auxDef_12773 (τ, j) = (τ, j)) :
    (τ, j) ∈ E.auxDef_252 := by
  classical
  simp only [AuxNs3964.auxDef_252, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem le_of_alg_hom_lem_36 (E : AuxNs3964 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.auxDef_252, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.algHomDef_114 σ r τ j k ≤ 1 := by
  rw [lt_of_alg_hom_lem_14]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (mem_of_alg_hom_lem_38 E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem le_of_alg_hom_lem_27 (E : AuxNs3964 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.auxDef_252, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.algHomDef_114 σ r τ j (k + 1) ≤ E.algHomDef_114 σ r τ j k := by
  rw [lt_of_alg_hom_lem_14, lt_of_alg_hom_lem_14]
  by_cases hc : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k + 1 < r
  · have h_step_20869 : k < r := by have := hc.2.2; omega
    have hc' : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, h_step_20869⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (mem_of_alg_hom_lem_38 E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem eq_zero_of_alg_hom_lem_14 (E : AuxNs3964 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.algHomDef_114 σ r τ j k = 0 := by
  rw [lt_of_alg_hom_lem_14, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem le_of_alg_hom_lem_28 (E : AuxNs3964 L) {v : AuxNs4072 L} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.aux_sym_8338 v τ k μ ≤ 1 := by
  classical
  simp only [AuxNs3964.aux_sym_8338]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.aux_sym_7328, μ ∈ E.aux_sym_3794 j₀
  · obtain ⟨j₀, aux_sym_1391, h_step_403⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem h_step_403, Pi.one_apply, mul_one]
      exact aux_sym_6589 τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.aux_sym_3794 b := fun h => hb (aux_eq_lem_14158 E h h_step_403)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h aux_sym_1391).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.aux_sym_3794 j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem of_alg_hom_lem_64 (E : AuxNs3964 L) (v : AuxNs4072 L) (τ : L ≃ₐ[ℚ] L) : E.g.AuxNs4445 (E.aux_sym_8338 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [AuxNs3964.aux_sym_8338]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.aux_decl_89 j
    · rw [Set.indicator_of_mem ((aux_iff_lem_226 E hμ).2 hc),
        Set.indicator_of_mem ((aux_iff_lem_226 E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.aux_sym_3794 j := fun h => hc ((aux_iff_lem_226 E hμ).1 h)
      have h2 : μ' ∉ E.aux_sym_3794 j := fun h => hc ((aux_iff_lem_226 E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [AuxNs3964.aux_sym_8338]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.aux_sym_3794 j := by
      intro h
      simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (aux_lt_lem_861 E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem of_alg_hom_lem_69 (E : AuxNs3964 L) {v : AuxNs4072 L} {m : ℕ} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    AuxNs5949 m (E.aux_sym_8338 v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => le_of_alg_hom_lem_28 E aux_sym_6589 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.aux_sym_7328, v τ j k * (E.aux_sym_3794 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_lem_29 E j)).const_mul _)
  · simp only [AuxNs3964.aux_sym_8338]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [AuxNs3964.aux_sym_8338, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem aux_lem_32151 (E : AuxNs3964 L) {v : AuxNs4072 L} {m : ℕ} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) :=
  fun τ => ⟨of_alg_hom_lem_69 E aux_sym_6589 hanti hm τ, of_alg_hom_lem_64 E v τ, fun k μ => le_of_alg_hom_lem_28 E aux_sym_6589 τ k μ⟩

theorem finset_sum_mem_of_alg_hom_lem (E : AuxNs3964 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * aux_sym_10827 m (E.aux_sym_8338 (E.algHomDef_114 σ F)) (E.aux_sym_8338 (E.algHomDef_114 σ F)) =
      ∑ V ∈ E.auxDef_252, E.auxDef_5233 * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.aux_decl_89 j, (E.g.aux_sym_2084 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.aux_sym_3794 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.aux_decl_89 j, μ ∈ E.g.aux_sym_2084 t := by
        simpa [AuxNs3964.aux_sym_3794] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (aux_eq_lem_7828 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.aux_decl_89 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.fld_1473
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [AuxNs3964.aux_decl_89, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_step_25863 : ∀ j, IntegrableOn (fun μ : ℝ => (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => AuxNs589.integrable_indicator_lem_4 E.g t
  have h_step_19583 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ = E.auxDef_5233 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => AuxNs589.integrable_indicator_lem_4 E.g t]
    simp_rw [AuxNs589.integral_indicator_eq_lem_8]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, AuxNs3964.auxDef_5233]
  have hsq : ∀ τ k μ, ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 * (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [AuxNs3964.aux_sym_8338, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.aux_sym_7328, μ ∈ E.aux_sym_3794 j₀
    · obtain ⟨j₀, aux_sym_1391, h_step_403⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.aux_sym_7328, b ≠ j₀ → μ ∉ E.aux_sym_3794 b :=
        fun b _ hb h => hb (aux_eq_lem_14158 E h h_step_403)
      have e1 : ∑ j ∈ Finset.range E.aux_sym_7328, ((E.algHomDef_114 σ F τ j k * (E.aux_sym_3794 j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.algHomDef_114 σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_step_403]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h aux_sym_1391).elim
      have e2 : ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 * (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ =
          (E.algHomDef_114 σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_step_403]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h aux_sym_1391).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.aux_sym_7328, μ ∉ E.aux_sym_3794 j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.aux_sym_7328, ((E.algHomDef_114 σ F τ j k * (E.aux_sym_3794 j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 * (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have h_step_3006 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 * E.auxDef_5233 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.aux_sym_8338 (E.algHomDef_114 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.aux_sym_7328, (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 * ((E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (h_step_25863 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_step_19583]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.algHomDef_114 σ F τ j k : ℝ) ^ 2 =
      if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold AuxNs3964.algHomDef_114
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_step_48525 := h1 (τ, j) k
        rw [hA] at h_step_48525 ⊢
        have : σ (τ, j) k = 0 := le_antisymm h_step_48525 (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.aux_sym_7328 →
      E.auxDef_12773 (E.auxDef_12773 x) = E.auxDef_12773 x ∧ (E.auxDef_12773 x).2 < E.aux_sym_7328 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.fld_423
    have h1 := Nat.mod_add_div (E.aux_sym_7328 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.aux_sym_7328 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have aux_sym_6142 : (E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j') / E.m₁) * τ'),
          j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ + (E.aux_sym_7328 - 1 - (j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - j') / E.m₁) * τ', j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁)
      rw [aux_sym_6142, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.aux_sym_7328 - 1 - j') / E.m₁ * E.m₁ < E.aux_sym_7328
      simp only at hj'
      omega
  have h_step_52232 : E.auxDef_252 = (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = x) := by
    ext x
    simp only [AuxNs3964.auxDef_252, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold aux_sym_10827 integralNnrealFinsetDef
  simp_rw [h_step_3006]
  rw [h_step_52232, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.aux_sym_7328 := Finset.mem_range.1 hj
  by_cases ht : E.auxDef_12773 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end MeasurableMeasureNs74

end aux_sym_10207.AuxNs3964.AuxNs5495

end
