module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def card_le_lem_910 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem convex_measure_eq_lem_3492 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (card_le_lem_910 (2 * θ) j x) θ = card_le_lem_910 θ (2 * j) x := by
  unfold card_le_lem_910
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem convex_measure_eq_lem_3788 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : card_le_lem_910 (2 * θ) j x - θ = card_le_lem_910 θ (2 * j + 1) x := by
  unfold card_le_lem_910
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem convex_measure_eq_lem_3592 {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * card_le_lem_910 (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold card_le_lem_910
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem convex_measure_le_lem_1480 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : card_le_lem_910 t j x ≤ t := min_le_left _ _

theorem convex_measure_le_lem_98 (t : ℝ≥0) (j : ℕ) : Monotone (card_le_lem_910 t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem measurable_eq_zero_lem_8 (t : ℝ≥0) (j : ℕ) : card_le_lem_910 t j 0 = 0 := by simp [card_le_lem_910]

theorem measurable_mono_eq_zero_lem (t : ℝ≥0) (j : ℕ) : Measurable (card_le_lem_910 t j) := by
  unfold card_le_lem_910
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem ConvexMeasureNs1910.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : ConvexMeasureNs1910 n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, h_exists_hyp_268, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (h_exists_hyp_268 m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem ConvexMeasureNs1910.convex_measure_eq_lem_94 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) :
    ConvexMeasureNs1910 n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem ConvexMeasureNs1910.core_arithmetic_eq_lem_220 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) :
    ConvexMeasureNs1910 n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem ConvexMeasureNs1910.card_le_lem_910 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) (j : ℕ) :
    ConvexMeasureNs1910 n fun m μ => card_le_lem_910 t j (a m μ) :=
  ha.comp (convex_measure_le_lem_98 t j) (measurable_mono_eq_zero_lem t j) (measurable_eq_zero_lem_8 t j)

theorem ConvexMeasureNs1910.sum_mem_lem_8 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) :
    ConvexMeasureNs1910 n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section WittSubspaceNs1054
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.artin_galois_prop_of_prime_lem_44 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.ConvexMeasureNs74 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.mono {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.ConvexMeasureNs74 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, core_arithmetic_eq_zero_lem_46, hfe.trans he, hf⟩

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.artin_galois_prop_of_prime_lem_48 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a q B e) (hq : q = q') :
    w.ConvexMeasureNs74 ω S n a q' B e := by
  subst hq
  exact h

end WittSubspaceNs1054

end AnalyticZeroFree
