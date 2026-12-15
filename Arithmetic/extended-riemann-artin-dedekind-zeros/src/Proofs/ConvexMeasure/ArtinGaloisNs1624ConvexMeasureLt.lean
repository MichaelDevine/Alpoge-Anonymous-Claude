module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ConvexMeasure.ConvexMeasureNs294ConvexMeasureNot
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs294

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

open Classical in
def IsConvexMeasureLtPred22 (f : ArtinGaloisNs950 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : ArtinGaloisNs950 L :=
  fun τ j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) ∈ A then f τ j else 0

def convexMeasureDef_220 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ArtinGaloisNs950 L := IsConvexMeasureLtPred22 E f {V}

open Classical in
def convexMeasureDef_392 (v : ConvexMeasureNs1294 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : ConvexMeasureNs1294 L :=
  fun τ j k => if E.IsLogExpLePred8 (τ, j) ∈ A then v τ j k else 0

theorem convex_measure_eq_lem_4972 (v : ConvexMeasureNs1294 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    convexMeasureDef_392 E v {V} = E.matrixDef_392 v V := by
  funext τ j k
  simp only [convexMeasureDef_392, SchemesCurvesNs564.matrixDef_392]
  by_cases hV : E.IsLogExpLePred8 (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem convex_measure_eq_lem_5770 (v : ConvexMeasureNs1294 L) : E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v E.IsSumProdNeZeroPred) = E.convex_measure_ne_zero_lem_166 v := by
  funext τ k μ
  unfold SchemesCurvesNs564.convex_measure_ne_zero_lem_166
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [convexMeasureDef_392]
  rw [if_pos (convex_measure_lt_lem_252 E τ (Finset.mem_range.1 hj))]

open Classical in
theorem convex_measure_eq_lem_5816 (v : ConvexMeasureNs1294 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v (insert V A)) = E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) + E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) := by
  funext τ k μ
  simp only [Pi.add_apply, SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [convexMeasureDef_392, SchemesCurvesNs564.matrixDef_392, Finset.mem_insert]
  by_cases h1 : E.IsLogExpLePred8 (τ, j) = V
  · have h2 : E.IsLogExpLePred8 (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.IsLogExpLePred8 (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem sum_le_lem_664 (v : ConvexMeasureNs1294 L) : E.convex_measure_ne_zero_lem_166 v = ∑ V ∈ E.IsSumProdNeZeroPred, E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.matrixDef_392]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (convex_measure_lt_lem_252 E τ (Finset.mem_range.1 hj))]

theorem convex_measure_le_lem_408 {v : ConvexMeasureNs1294 L} {f : ArtinGaloisNs950 L} (h : ∀ τ k μ, E.convex_measure_ne_zero_lem_166 v τ k μ ≤ E.IsSubmoduleIffPred f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) τ k μ ≤ E.IsSubmoduleIffPred (IsConvexMeasureLtPred22 E f A) τ k μ := by
  by_cases hμ : ∃ ideal_zmod_eventually_lem < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem
  · obtain ⟨ideal_zmod_eventually_lem, hj0, h0⟩ := hμ
    have core_arithmetic_eq_lem_15176 := h τ k μ
    rw [convex_measure_eq_lem_5414 E _ hj0 h0, convex_measure_lt_lem_32 E _ hj0 h0] at core_arithmetic_eq_lem_15176
    rw [convex_measure_eq_lem_5414 E _ hj0 h0, convex_measure_lt_lem_32 E _ hj0 h0]
    simp only [convexMeasureDef_392]
    by_cases hA : E.IsLogExpLePred8 (τ, ideal_zmod_eventually_lem) ∈ A
    · have hc : IsConvexMeasureLtPred22 E f A τ ideal_zmod_eventually_lem = f τ ideal_zmod_eventually_lem := by
        simp only [IsConvexMeasureLtPred22]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact core_arithmetic_eq_lem_15176
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [convex_measure_eq_zero_lem_384 E _ hμ]
    exact zero_le

theorem convex_measure_prop_lem_848 {m : ℕ} {v : ConvexMeasureNs1294 L} (h : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.CoreArithmeticNs2718).filter (fun j => E.IsLogExpLePred8 (τ, j) ∈ A), E.artinGaloisDef_566 j with hS
  have h_step_hyp_57186 : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => measurable_lt_lem_2 E j
  have h_iff_hyp_16 : ∀ {ideal_zmod_eventually_lem : ℕ} {μ : ℝ}, ideal_zmod_eventually_lem < E.CoreArithmeticNs2718 → μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem → (μ ∈ S ↔ E.IsLogExpLePred8 (τ, ideal_zmod_eventually_lem) ∈ A) := by
    intro ideal_zmod_eventually_lem μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, h_log_height_le_hyp_6⟩
      have h_inj_hyp_84 := (Finset.mem_filter.1 hj).2
      by_cases h_step_hyp_38906 : j = ideal_zmod_eventually_lem
      · exact h_step_hyp_38906 ▸ h_inj_hyp_84
      · exact (convex_measure_not_lem E h_step_hyp_38906 h_log_height_le_hyp_6 h0).elim
    · intro hA
      exact ⟨ideal_zmod_eventually_lem, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) τ k = S.indicator (E.convex_measure_ne_zero_lem_166 v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ ideal_zmod_eventually_lem < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem
    · obtain ⟨ideal_zmod_eventually_lem, hj0, h0⟩ := hμ
      rw [convex_measure_eq_lem_5414 E _ hj0 h0]
      simp only [convexMeasureDef_392]
      by_cases hA : E.IsLogExpLePred8 (τ, ideal_zmod_eventually_lem) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((h_iff_hyp_16 hj0 h0).2 hA), convex_measure_eq_lem_5414 E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((h_iff_hyp_16 hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [convex_measure_eq_zero_lem_384 E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', convex_measure_eq_zero_lem_384 E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.convex_measure_ne_zero_lem_166 (convexMeasureDef_392 E v A) τ k μ ≤ E.convex_measure_ne_zero_lem_166 v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator h_step_hyp_57186
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [convex_measure_iff_lem_132 E hμ, convex_measure_iff_lem_132 E hμ']
    by_cases h_le_hyp_5492 : μ ∈ S
    · rw [Set.indicator_of_mem h_le_hyp_5492, Set.indicator_of_mem (hiff.1 h_le_hyp_5492)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem h_le_hyp_5492, Set.indicator_of_notMem (fun h' => h_le_hyp_5492 (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases h_le_hyp_5492 : μ ∈ S
    · rw [Set.indicator_of_mem h_le_hyp_5492, h0]
    · rw [Set.indicator_of_notMem h_le_hyp_5492]

theorem convex_measure_le_lem_3034 {m : ℕ} {f : ArtinGaloisNs950 L} (h : ∀ τ j, f τ j ≤ m) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred f) := by
  intro τ
  have hle : ∀ k μ, E.IsSubmoduleIffPred f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ ideal_zmod_eventually_lem < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 ideal_zmod_eventually_lem
    · obtain ⟨ideal_zmod_eventually_lem, hj0, h0⟩ := hμ
      rw [convex_measure_lt_lem_32 E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [convex_measure_eq_zero_lem_172 E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.CoreArithmeticNs2718, if k < f τ j then (E.artinGaloisDef_566 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (measurable_lt_lem_2 E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [SchemesCurvesNs564.IsSubmoduleIffPred, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.card_le_lem_4 j
    · rw [Set.indicator_of_mem ((convex_measure_iff_lem_132 E hμ).2 hij),
        Set.indicator_of_mem ((convex_measure_iff_lem_132 E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((convex_measure_iff_lem_132 E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((convex_measure_iff_lem_132 E hμ').1 h'))]
  · intro k μ hμ
    refine convex_measure_eq_zero_lem_172 E _ fun j hj hmem => ?_
    simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (convex_measure_le_lem_3306 E ht hj) hμt

open Classical in
theorem convex_measure_prop_lem_208 {m : ℕ} {f : ArtinGaloisNs950 L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.CoreArithmeticNs2718 ≤ j → f τ j = 0) :
    E.Chain2 m (E.matrix_linear_eq_lem_60 f) f := by
  suffices H : ∀ (n : ℕ) (f : ArtinGaloisNs950 L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.CoreArithmeticNs2718 ≤ j → f τ j = 0) →
      E.matrix_linear_eq_lem_60 f = n → E.Chain2 m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.CoreArithmeticNs2718
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.CoreArithmeticNs2718 ∧ 0 < f τ j := by
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      have : E.matrix_linear_eq_lem_60 f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (coeff_ne_zero_of_val_lem τ j (Finset.mem_range.1 hj))
      omega
    have h_eq_hyp_7432 := artin_galois_eq_lem_5822 E f τ hj (f τ j - 1)
    set f' : ArtinGaloisNs950 L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have h_le_hyp_7034 : E.matrix_linear_eq_lem_60 f' = n := by omega
    obtain ⟨F', hF', h_step_hyp_16408⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) h_le_hyp_7034
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases core_arithmetic_prop_lem_2620 : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), core_arithmetic_prop_lem_2620, h_step_hyp_16408]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases core_arithmetic_prop_lem_2620 : i = n + 1
      · rw [if_pos core_arithmetic_prop_lem_2620]
        exact hm τ' j'
      · rw [if_neg core_arithmetic_prop_lem_2620]
        exact hF'.2.2 i (by omega) τ' j'

theorem convex_measure_eq_lem_550 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.matrix_linear_eq_lem_60 (convexMeasureDef_220 E f V) = E.sumDef_312 f V := by
  unfold SchemesCurvesNs564.matrix_linear_eq_lem_60 SchemesCurvesNs564.sumDef_312 convexMeasureDef_220 IsConvexMeasureLtPred22
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.IsLogExpLePred8 (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem convex_measure_prop_lem_610 (f f' : ArtinGaloisNs950 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.IsArtinGaloisNeZeroPred16 (IsConvexMeasureLtPred22 E f A) (convexMeasureDef_220 E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [convexMeasureDef_220, IsConvexMeasureLtPred22] at hfx hfy
  have hA : E.IsLogExpLePred8 (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.IsLogExpLePred8 (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem witt_subspace_le_lem_1034 {m : ℕ} {f : ArtinGaloisNs950 L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.matrix_linear_eq_lem_60 f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h1 : E.matrix_linear_eq_lem_60 f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.CoreArithmeticNs2718 * m) := by
    unfold SchemesCurvesNs564.matrix_linear_eq_lem_60
    calc ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, f τ j ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.CoreArithmeticNs2718, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.matrix_linear_eq_lem_60 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.CoreArithmeticNs2718 : ℝ) * m) := by exact_mod_cast h1
  have hd := card_le_lem_338 E
  have hK := convex_measure_le_lem_1506 E
  calc (E.matrix_linear_eq_lem_60 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.CoreArithmeticNs2718 : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg h_diff_hyp 3]

theorem card_le_lem_596 : (E.IsSumProdNeZeroPred.card : ℝ) ≤ E.Z ^ 2 := by
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h1 : E.IsSumProdNeZeroPred.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.CoreArithmeticNs2718 := by
    classical
    unfold SchemesCurvesNs564.IsSumProdNeZeroPred
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.IsSumProdNeZeroPred.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 := by exact_mod_cast h1
  have hd := card_le_lem_338 E
  have hK := convex_measure_le_lem_1506 E
  calc (E.IsSumProdNeZeroPred.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem convex_measure_prop_lem_1070 {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.SchemesCurvesNs40 m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have h_mem_hyp_920 := convex_measure_le_lem_1442 E
  have IsConvexMeasureExistsPred82 := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have polynomial_rings_le_lem_1056 := mul_le_mul_of_nonneg_left a2 (pow_nonneg h_diff_hyp 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold SchemesCurvesNs564.Υ SchemesCurvesNs564.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem convex_measure_eq_lem_7320 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : towerBound → convexMeasureDef_696 E.w.D E.top)
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) : E.tensor_liouville_le_lem_2 r (E.artin_galois_prop_of_card_lem_82 r X H) = E.tensor_liouville_le_lem_2 r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (convex_measure_le_lem_2822 E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [zmod_eq_lem_760 E r (E.artin_galois_prop_of_card_lem_82 r X H)]
  simp only [SchemesCurvesNs564.artin_galois_prop_of_card_lem_82]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem artin_galois_prop_lem_2910 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : towerBound → convexMeasureDef_696 E.w.D E.top)
    (H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) (h : MatrixLinearNs1134 (fun o => (X o, H o))) : MatrixLinearNs1134 (E.artin_galois_prop_of_card_lem_82 r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := convex_measure_eq_zero_of_disjoint_lem E hr
  have polynomial_rings_le_lem_644 := artin_galois_prop_lem_566 E hr X H h
  obtain ⟨hu, -⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_prop_of_card_lem_82 (E.tensor_liouville_le_lem_2 r X) H polynomial_rings_le_lem_644
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.artinGaloisDef_740 r →
      MatrixLinearNs1134 (fun o (j : E.w.D) => ((((E.tensor_liouville_le_lem_2 r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624

end

