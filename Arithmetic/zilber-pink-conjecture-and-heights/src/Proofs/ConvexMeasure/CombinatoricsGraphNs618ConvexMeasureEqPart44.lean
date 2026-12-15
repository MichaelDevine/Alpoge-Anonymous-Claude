module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart59
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

private lemma convex_measure_eq_zero_lem_130 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : core_arithmetic_prop_of_matrix_lem j I m μ ≤ 1 := by
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma measurable_eq_zero_lem_20 (j : ℕ) : core_arithmetic_prop_of_matrix_lem j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs <;> simp

private lemma measurable_prop_lem_56 (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (core_arithmetic_prop_of_matrix_lem j I m) := by
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma measurable_sum_le_lem (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : core_arithmetic_prop_of_matrix_lem j I (m + 1) μ ≤ core_arithmetic_prop_of_matrix_lem j I m μ := by
  unfold core_arithmetic_prop_of_matrix_lem
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma sum_mem_of_measurable_lem_4 {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    ConvexMeasureNs1910 n (∑ d ∈ s, core_arithmetic_prop_of_matrix_lem (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => core_arithmetic_prop_of_matrix_lem (j d) (I d) m μ)
      (fun d hd => measurable_prop_lem_56 (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, core_arithmetic_prop_of_matrix_lem (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => convex_measure_eq_zero_lem_130 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => measurable_sum_le_lem _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [core_arithmetic_prop_of_matrix_lem, this]

private lemma log_le_lem_1102 {ω : ConvexMeasureNs10} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (h_eq_hyp_5914 : ArtinGaloisNs1154 ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨diff_on_diff_exists_lem_8, hq⟩ := h_eq_hyp_5914 ()
  have h4 := hq P hP
  have h_lt_hyp_200 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have h_mem_hyp_3346 : (0 : ℝ) < (P : ℝ) ^ n := pow_pos h_lt_hyp_200 n
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log h_mem_hyp_3346 hle
    _ ≤ S := diff_on_diff_exists_lem_8

private lemma convex_measure_prop_of_prime_lem_54 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem log_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : IsLogExpPrimeExistsPred L) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ T → 100 ≤ T → T ^ c ≤ S → w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.ArtinGaloisNs1154 ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.ConvexMeasureNs74 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q polynomial_rings_eq_lem_1442 p hreg prop_fld_2202 hT hTS h_step_hyp_14172 h_le_hyp_15186 hn1 hnS hp0 hmono core_arithmetic_exists_lem_630 card_le_fld_18 h_step_hyp_22142 h_norm_le_hyp_68 h_step_hyp_43328 h_eq_hyp_5914 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have h_le_hyp_14176 : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have h_prod_le_hyp_12 : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with h_step_hyp_21154
  have h_coeff_val_ne_zero_hyp : s ⊆ Finset.range n := Finset.filter_subset _ _
  have h_card_le_hyp_246 : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with h_step_hyp_7092
  have h_mem_hyp_1064 : (0 : ℝ) < T ^ c := pow_pos val_fld_2864 c
  have h_le_hyp_10496 : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := h_prod_le_hyp_12 (d + 1) (by simp at hd; omega)
    positivity
  have h_step_hyp_59286 := log_le_lem_1102 (by linarith) h_eq_hyp_5914.combinatoricsGraphDef_32
  have h_step_hyp_10934 : ∀ t ⊆ Finset.range n, ConvexMeasureShapesNs ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, h_step_hyp_59286⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [h_step_hyp_7092, Finset.sum_apply]
      rw [this]
      exact sum_mem_of_measurable_lem_4 t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, h_step_hyp_7092]
          exact Finset.sum_le_sum fun d _ => convex_measure_eq_zero_lem_130 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have matrix_linear_le_lem_796 : ∀ d ∈ s, ConvexMeasureShapesNs ω S n (a d) := by
    intro d hd
    have := h_step_hyp_10934 {d} (by simpa using h_coeff_val_ne_zero_hyp hd)
    simpa using this
  have h_step_hyp_22144 : ∀ d ∈ s, w.ConvexMeasureNs74 ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using h_coeff_val_ne_zero_hyp hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := h_le_hyp_14176 (d + 1) (by omega)
    have h_le_hyp_7260 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := h_prod_le_hyp_12 (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have h_step_hyp_32994 : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg prop_fld_2202 hT hTS h_step_hyp_14172 h_le_hyp_15186 (by omega) (by omega)
      (h_prod_le_hyp_12 d (by omega)) (core_arithmetic_exists_lem_630 d hdn) hlt (h_le_hyp_7260.trans card_le_fld_18) (h_le_hyp_7260.trans h_step_hyp_22142)
      ((mul_le_mul_of_nonneg_left h_le_hyp_7260 h_step_hyp_32994).trans h_norm_le_hyp_68) h_step_hyp_43328
  have h_sum_hyp_226 : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg h_coeff_val_ne_zero_hyp (fun d hd _ => h_le_hyp_10496 d hd)
  have h_step_hyp_53286 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 hreg s ((by exact_mod_cast h_card_le_hyp_246 : (s.card : ℝ) ≤ n).trans hnS) matrix_linear_le_lem_796
    (h_step_hyp_10934 s h_coeff_val_ne_zero_hyp) h_eq_hyp_5914 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum h_le_hyp_10496 (h_coeff_val_ne_zero_hyp hd)).trans hG) (h_sum_hyp_226.trans hG)
    (fun _ _ => h_step_hyp_53286) h_step_hyp_22144
  have sumDef_588 : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, core_arithmetic_prop_of_matrix_lem (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, h_step_hyp_7092, h_step_hyp_21154]
    symm
    refine Finset.sum_filter_of_ne fun d _ coeff_ne_zero_of_val_lem => ?_
    by_contra hlt
    apply coeff_ne_zero_of_val_lem
    rw [Set.Ioc_eq_empty hlt, measurable_eq_zero_lem_20]
  rw [sumDef_588]
  refine convex_measure_prop_of_prime_lem_54 hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_le_hyp_246) (inv_nonneg.mpr val_fld_2864.le)
  linarith

end AnalyticZeroFree.Field.Quantitative
