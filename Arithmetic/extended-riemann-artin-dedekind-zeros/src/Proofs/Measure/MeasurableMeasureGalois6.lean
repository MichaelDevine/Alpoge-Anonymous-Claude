module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1137
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_22523 (g : aux_sym_6503) {i j : ℕ} (hij : i < j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.fld_2681.le)
  have := mul_le_mul_of_nonneg_left e g.fld_2271.le
  linarith

private theorem aux_lem_31427 (g : aux_sym_6503) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact aux_lem_22523 g h
  · exact (aux_lem_22523 g h).symm

private theorem aux_iff_lem_226 (E : AuxNs3964 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.aux_sym_2084 i) :
    μ ∈ E.aux_sym_3794 j ↔ i ∈ E.aux_decl_89 j := by
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (aux_lem_31427 E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem aux_eq_lem_11446 (E : AuxNs3964 L) {t j j' : ℕ} (h : t ∈ E.aux_decl_89 j) (h' : t ∈ E.aux_decl_89 j') :
    j = j' := by
  simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.fld_1473
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem aux_eq_lem_2906 (E : AuxNs3964 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.aux_sym_3794 j)
    (h' : μ ∈ E.aux_sym_3794 j') : j = j' := by
  have h0 := h
  simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact aux_eq_lem_11446 E ht ((aux_iff_lem_226 E hμt).mp h')

private theorem measurable_lem_29 (E : AuxNs3964 L) (j : ℕ) : MeasurableSet (E.aux_sym_3794 j) := by
  simp only [AuxNs3964.aux_sym_3794]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [aux_sym_6503.aux_sym_2084]
    exact measurableSet_Ioc

theorem aux_lem_30752 (E : AuxNs3964 L) {m r : ℕ} {f : AuxNs3964.AuxNs2220 L} (h : E.AuxNs423 m r f) : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 f) := by
  obtain ⟨F, ⟨-, -, hle⟩, h_step_34781⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => h_step_34781 ▸ hle r le_rfl τ j
  intro τ
  have h_step_22516 : ∀ k μ, E.aux_sym_205 f τ k μ ≤ 1 := by
    intro k μ
    simp only [AuxNs3964.aux_sym_205]
    by_cases hex : ∃ j ∈ Finset.range E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ aux_sym_8036
        have hμ' : μ ∉ E.aux_sym_3794 j' := fun h' => aux_sym_8036 (aux_eq_lem_2906 E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, h_step_22516⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    h_step_22516⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.aux_sym_7328,
      (if k < f τ j then (E.aux_sym_3794 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (measurable_lem_29 E j)
    · exact measurable_const
  · simp only [AuxNs3964.aux_sym_205]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [AuxNs3964.aux_sym_205, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [AuxNs3964.aux_sym_205]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.aux_sym_3794 j ↔ μ' ∈ E.aux_sym_3794 j :=
      (aux_iff_lem_226 E hμ).trans (aux_iff_lem_226 E hμ').symm
    by_cases hj : μ ∈ E.aux_sym_3794 j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [AuxNs3964.aux_sym_205]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_step_14393 : μ ∉ E.aux_sym_3794 j := by
      intro aux_sym_7472
      simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion₂] at aux_sym_7472
      obtain ⟨t, ht, hμt⟩ := aux_sym_7472
      have h_step_39851 : j < E.aux_sym_7328 := Finset.mem_range.mp hj
      have aux_sym_9582 : t < E.g.K := by
        simp only [AuxNs3964.aux_decl_89, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.aux_sym_7328 * E.N₁ := Nat.mul_le_mul_right _ h_step_39851
        have h4 := E.aux_sym_8422
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t aux_sym_9582 hμt
    simp [Set.indicator_of_notMem h_step_14393]

end aux_sym_10207.AuxNs1137

end
