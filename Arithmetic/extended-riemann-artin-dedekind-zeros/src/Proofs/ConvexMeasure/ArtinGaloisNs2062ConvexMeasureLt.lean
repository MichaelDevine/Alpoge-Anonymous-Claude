module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PolynomialRingsNs304

theorem convex_measure_lt_lem_194 (g : CoreArithmeticNs2422) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (ht : μ ∈ g.absDef_114 t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → False := by
    intro a b hab ha hb
    have h_lt_hyp_1894 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h_lt_hyp_1894
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.val_fld_6058.le)) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem convex_measure_le_lem_2626 (E : SchemesCurvesNs564 L) {j j' t : ℕ} (h : t ∈ E.card_le_lem_4 j) (h' : t ∈ E.card_le_lem_4 j') : j = j' := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem exp_mono_eq_lem_2 (E : SchemesCurvesNs564 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.artinGaloisDef_566 j) (h' : μ ∈ E.artinGaloisDef_566 j') :
    j = j' := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_le_hyp_10928⟩ := h'
  rw [convex_measure_lt_lem_194 E.g hμt h_le_hyp_10928] at ht
  exact convex_measure_le_lem_2626 E ht ht'

theorem convex_measure_iff_lem_42 (E : SchemesCurvesNs564 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.absDef_114 i) :
    μ ∈ E.artinGaloisDef_566 j ↔ i ∈ E.card_le_lem_4 j := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [convex_measure_lt_lem_194 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem convex_measure_le_lem_2818 (E : SchemesCurvesNs564 L) {j t : ℕ} (hj : j < E.CoreArithmeticNs2718) (ht : t ∈ E.card_le_lem_4 j) : t < E.g.K := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
  rw [E.matrix_linear_eq_lem_10742]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.CoreArithmeticNs2718 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem measurable_eq_lem_42 (E : SchemesCurvesNs564 L) (j : ℕ) : MeasurableSet (E.artinGaloisDef_566 j) := by
  unfold SchemesCurvesNs564.artinGaloisDef_566
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

theorem convex_measure_le_lem_1066 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.convex_measure_ne_zero_lem_166 v τ k μ ≤ 1 := by
  classical
  simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j₀
  · obtain ⟨j₀, prop_fld_236, h_step_hyp_500⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem h_step_hyp_500, Pi.one_apply, mul_one]
      exact core_arithmetic_eq_lem_15176 τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.artinGaloisDef_566 b := fun h => hb (exp_mono_eq_lem_2 E h h_step_hyp_500)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h prop_fld_236).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.artinGaloisDef_566 j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem convex_measure_mem_lem_144 (E : SchemesCurvesNs564 L) (v : ConvexMeasureNs1294 L) (τ : L ≃ₐ[ℚ] L) : E.g.CoreArithmeticNs2604 (E.convex_measure_ne_zero_lem_166 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.card_le_lem_4 j
    · rw [Set.indicator_of_mem ((convex_measure_iff_lem_42 E hμ).2 hc),
        Set.indicator_of_mem ((convex_measure_iff_lem_42 E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.artinGaloisDef_566 j := fun h => hc ((convex_measure_iff_lem_42 E hμ).1 h)
      have h2 : μ' ∉ E.artinGaloisDef_566 j := fun h => hc ((convex_measure_iff_lem_42 E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.artinGaloisDef_566 j := by
      intro h
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (convex_measure_le_lem_2818 E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem convex_measure_prop_lem_1750 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} {m : ℕ} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => convex_measure_le_lem_1066 E core_arithmetic_eq_lem_15176 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    convex_measure_mem_lem_144 E v τ, fun k μ => convex_measure_le_lem_1066 E core_arithmetic_eq_lem_15176 τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.CoreArithmeticNs2718, v τ j k * (E.artinGaloisDef_566 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_eq_lem_42 E j)).const_mul _)
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem artin_galois_le_lem_3650 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} {g : ArtinGaloisNs950 L} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.convex_measure_ne_zero_lem_166 v τ k μ ≤ E.IsSubmoduleIffPred g τ k μ := by
  classical
  simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (core_arithmetic_eq_lem_15176 τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem artin_galois_lt_lem_890 (E : SchemesCurvesNs564 L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = E.IsLogExpLePred8 x := by
  have hm := E.prop_fld_324
  have h1 := Nat.div_add_mod' (E.CoreArithmeticNs2718 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.CoreArithmeticNs2718 - 1 - x.2) E.m₁
  have h0 : (E.CoreArithmeticNs2718 - 1 - (x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁ + (E.CoreArithmeticNs2718 - 1 - (x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem convex_measure_lt_lem_72 (E : SchemesCurvesNs564 L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.CoreArithmeticNs2718) : (E.IsLogExpLePred8 x).2 < E.CoreArithmeticNs2718 := by
  have h3 := Nat.div_mul_le_self (E.CoreArithmeticNs2718 - 1 - x.2) E.m₁
  show x.2 + (E.CoreArithmeticNs2718 - 1 - x.2) / E.m₁ * E.m₁ < E.CoreArithmeticNs2718
  omega

end PolynomialRingsNs304

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2062
