module
public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4432
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1002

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

theorem aux_eq_lem_14158 (E : AuxNs3964 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.aux_sym_3794 j) (h' : μ ∈ E.aux_sym_3794 j') :
    j = j' := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_step_39071⟩ := h'
  rw [aux_eq_lem_7828 E.g hμt h_step_39071] at ht
  exact aux_lem_20488 E ht ht'

theorem aux_iff_lem_226 (E : AuxNs3964 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.aux_sym_2084 i) :
    μ ∈ E.aux_sym_3794 j ↔ i ∈ E.aux_decl_89 j := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [aux_eq_lem_7828 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem aux_lt_lem_861 (E : AuxNs3964 L) {j t : ℕ} (hj : j < E.aux_sym_7328) (ht : t ∈ E.aux_decl_89 j) : t < E.g.K := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
  rw [E.aux_sym_8422]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.aux_sym_7328 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem measurable_lem_29 (E : AuxNs3964 L) (j : ℕ) : MeasurableSet (E.aux_sym_3794 j) := by
  unfold AuxNs3964.aux_sym_3794
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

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

theorem aux_lem_32151 (E : AuxNs3964 L) {v : AuxNs4072 L} {m : ℕ} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => le_of_alg_hom_lem_28 E aux_sym_6589 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    of_alg_hom_lem_64 E v τ, fun k μ => le_of_alg_hom_lem_28 E aux_sym_6589 τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.aux_sym_7328, v τ j k * (E.aux_sym_3794 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_lem_29 E j)).const_mul _)
  · simp only [AuxNs3964.aux_sym_8338]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [AuxNs3964.aux_sym_8338, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem le_of_alg_hom_lem_90 (E : AuxNs3964 L) {v : AuxNs4072 L} {g : AuxNs2220 L} (aux_sym_6589 : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.aux_sym_8338 v τ k μ ≤ E.aux_sym_205 g τ k μ := by
  classical
  simp only [AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (aux_sym_6589 τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem eq_of_alg_hom_lem_286 (E : AuxNs3964 L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.auxDef_12773 (E.auxDef_12773 x) = E.auxDef_12773 x := by
  have hm := E.fld_423
  have h1 := Nat.div_add_mod' (E.aux_sym_7328 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.aux_sym_7328 - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.aux_sym_7328 - 1 - x.2) E.m₁
  have h0 : (E.aux_sym_7328 - 1 - (x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁ + (E.aux_sym_7328 - 1 - (x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem lt_of_alg_hom_lem_7 (E : AuxNs3964 L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.aux_sym_7328) : (E.auxDef_12773 x).2 < E.aux_sym_7328 := by
  have h3 := Nat.div_mul_le_self (E.aux_sym_7328 - 1 - x.2) E.m₁
  show x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁ < E.aux_sym_7328
  omega

end AuxNs1002

end aux_sym_10207.AuxNs3964.AuxNs4432
