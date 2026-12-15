module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176

theorem sum_mem_lem_1948 (σ : ℕ → ℝ) {t n : ℕ} (h : t ≤ n) :
    ∑ a ∈ Finset.Ico t n, (σ a - σ (a + 1)) = σ t - σ n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

theorem sum_le_lem_462 {r a b : ℕ} (ha : a < r) (_hb : b < r) :
    ((min a b + 1 : ℕ) : ℝ) = ∑ t ∈ Finset.range r, if t ≤ a ∧ t ≤ b then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range r).filter (fun t => t ≤ a ∧ t ≤ b) = Finset.range (min a b + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem sum_mem_lem_2054 (σ : ℕ → ℝ) (r : ℕ) (h0 : ∀ j, r ≤ j → σ j = 0) :
    ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.range r, σ t ^ 2 := by
  have key : ∀ t ∈ Finset.range r,
      ∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0) = σ t := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range r).filter (fun a => t ≤ a) = Finset.Ico t r := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf, sum_mem_lem_1948 σ ht.le, h0 r le_rfl, sub_zero]
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ)
      = ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r, ∑ t ∈ Finset.range r,
          (if t ≤ a then σ a - σ (a + 1) else 0) * (if t ≤ b then σ b - σ (b + 1) else 0) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb' => ?_
        rw [sum_le_lem_462 (Finset.mem_range.1 ha) (Finset.mem_range.1 hb'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : t ≤ a <;> by_cases h2 : t ≤ b <;> simp [h1, h2]
    _ = ∑ t ∈ Finset.range r, (∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0)) *
          (∑ b ∈ Finset.range r, (if t ≤ b then σ b - σ (b + 1) else 0)) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        simp_rw [Finset.sum_mul_sum]
    _ = ∑ t ∈ Finset.range r, σ t ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [key t ht, sq]

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem sum_mem_lem_928 {𝒦 : Set X} (h : CoreArithmeticNs488 𝒦) {σ' : Type} (s : Finset σ') (c : σ' → ℝ≥0)
    (u : σ' → X) (hu : ∀ a ∈ s, u a ∈ 𝒦) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun a => c a • u a) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (c a : ℝ) * c b * tensorLiouvilleDef_126 (u a) (u b) := by
  have hcu : ∀ a ∈ s, c a • u a ∈ 𝒦 := fun a ha => h.smul _ _ (hu a ha)
  have hP : (core_arithmetic_prop_lem_1546 s fun a => c a • u a) ∈ 𝒦 := (CombinatoricsGraphVarNs.abs_mem_lem_326 h).core_arithmetic_prop_lem_1546 hcu
  rw [← convex_measure_eq_zero_lem_266, CombinatoricsGraphVarNs.sum_mem_lem_1902 h hP hcu]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [convex_measure_eq_lem_500, CombinatoricsGraphVarNs.sum_mem_lem_1902 h (hcu a ha) hcu]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [convex_measure_le_lem_1476]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
