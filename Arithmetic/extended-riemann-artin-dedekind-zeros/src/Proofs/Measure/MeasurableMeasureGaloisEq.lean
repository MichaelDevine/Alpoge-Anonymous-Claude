module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldLe172

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasurableMeasureNs10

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

open Classical in
def auxDef_5408 (E : AuxNs3964 L) (f : AuxNs2220 L) : AuxNs2220 L := fun τ j =>
  if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) then E.algHomFinsetSumDef_4 f (τ, j) else 0

open Classical in
theorem lt_of_alg_hom_lem_32 (E : AuxNs3964 L) (f : AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    auxDef_5408 E f τ j = if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) then E.algHomFinsetSumDef_4 f (τ, j) else 0 := rfl

theorem le_of_alg_hom_lem_51 (E : AuxNs3964 L) {f : AuxNs2220 L} {F : ℕ} (hF : ∀ V, E.algHomFinsetSumDef_4 f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    auxDef_5408 E f τ j ≤ F := by
  rw [lt_of_alg_hom_lem_32]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem eq_of_alg_hom_lem_43 (E : AuxNs3964 L) (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.algHomFinsetSumDef_4 (auxDef_5408 E f) V = auxDef_5408 E f V.1 V.2 := by
  classical
  unfold AuxNs3964.algHomFinsetSumDef_4
  refine Finset.sum_eq_single V (fun b hb aux_sym_8036 => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [lt_of_alg_hom_lem_32, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.auxDef_12773 b = b := ht
    exact aux_sym_8036 (ht'.symm.trans hb.2)
  · rw [lt_of_alg_hom_lem_32, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem le_of_alg_hom_lem_6 (E : AuxNs3964 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : AuxNs2220 L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.auxDef_252, ∀ k, σ V k ≤ E.A) (h_step_41279 : ∀ V ∈ E.auxDef_252, ∀ k, E.algHomFinsetSumDef_4 f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.aux_sym_8338 (E.algHomDef_114 σ r) τ k μ ≤ E.aux_sym_205 (auxDef_5408 E f) τ k μ := by
  classical
  simp only [AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < auxDef_5408 E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (le_of_alg_hom_lem_36 E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.algHomDef_114 σ r τ j k = 0 := by
      rw [lt_of_alg_hom_lem_14]
      split_ifs with hc
      · rw [lt_of_alg_hom_lem_32, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [h_step_41279 _ (mem_of_alg_hom_lem_38 E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end MeasurableMeasureNs10

open MeasurableMeasureNs10 in
theorem aux_exists_lem_6 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ), E.AlgHomStruct2 f n m F Λ →
      aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) ∧
        E.AuxNs2658 m F (E.Z ^ k)⁻¹ (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := aux_le_lem_2430 hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have h_step_27709 : ∀ V ∈ E.auxDef_252, ∀ j, E.algHomDef_215 (sumDef_185 f) V j ≤ E.A := fun V hV j =>
    (E.le_of_alg_hom_lem_15 h hV j).trans h.fld_872
  have h_step_17965 : ∀ V ∈ E.auxDef_252, Antitone (E.algHomDef_215 (sumDef_185 f) V) := fun V hV =>
    (E.le_of_alg_hom_lem_59 (sumDef_185 f) hV).1
  have h_step_41279 : ∀ V ∈ E.auxDef_252, ∀ j, E.algHomFinsetSumDef_4 (sumDef_185 f) V ≤ j → E.algHomDef_215 (sumDef_185 f) V j = 0 :=
    fun V hV j hj => E.eq_zero_of_alg_hom_lem_38 (sumDef_185 f) hV hj
  have hon : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) :=
    aux_lem_32151 E (le_of_alg_hom_lem_36 E F h_step_27709) (le_of_alg_hom_lem_27 E F h_step_17965)
      (fun τ j k' hk' => eq_zero_of_alg_hom_lem_14 E _ (h.fld_2323.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.aux_sym_1418.trans h.n_le_m
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have aux_sym_9959 : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.fld_2323
      _ ≤ E.Z := h.fld_90
      _ ≤ E.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
  refine hc E hE m F _ (auxDef_5408 E (sumDef_185 f)) hm1 h.fld_90 h.aux_sym_2600 aux_sym_9959 (fun τ j => ?_) hon
    (fun τ k' μ => le_of_alg_hom_lem_6 E F h_step_27709 h_step_41279 τ k' μ) (fun V => ?_)
  · exact (le_of_alg_hom_lem_51 E h.aux_sym_2897 τ j).trans h.fld_2323
  · rw [eq_of_alg_hom_lem_43]
    exact le_of_alg_hom_lem_51 E h.aux_sym_2897 V.1 V.2

end aux_sym_10207.AuxNs3964

end
