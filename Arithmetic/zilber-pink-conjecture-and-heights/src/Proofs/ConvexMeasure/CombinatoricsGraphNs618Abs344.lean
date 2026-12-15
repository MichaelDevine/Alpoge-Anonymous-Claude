module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExists
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

def absDef_344 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def primeDef_194 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def sumPrimeDef (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m))

private theorem convex_measure_eq_lem_1136 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 (n + 1) (absDef_344 a c) := by
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact matrix_eq_lem_2602 0
    | succ m => exact (matrix_eq_lem_2602 (m + 1)).min (((matrix_eq_lem_2602 (m + 1)).add (polynomial_rings_eq_of_matrix_lem_166 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (matrix_linear_eq_lem_2192 0 μ)
    | succ m =>
      exact min_le_min (matrix_linear_eq_lem_2192 (m + 1) μ) (by gcongr; exacts [matrix_linear_eq_lem_2192 (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [absDef_344, norm_abs_le_lem_50 (m + 1) hm]

private theorem convex_measure_eq_lem_682 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 (n + 1) (primeDef_194 a c) := by
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (polynomial_rings_eq_of_matrix_lem_166 m).max (((matrix_eq_lem_2602 (m + 1)).add (polynomial_rings_eq_of_matrix_lem_166 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [matrix_linear_eq_lem_2192 (m + 1) μ, ac m μ])
  · funext μ
    simp [primeDef_194, zc m (by omega), norm_abs_le_lem_50 (m + 1) (by omega)]

private theorem zmod_le_lem_110 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : absDef_344 a c (m + 1) μ ≤ primeDef_194 a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : towerBound → ZMod (p ^ (n + 1))}

private theorem convex_measure_eq_lem_6136 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) :
    finrankSubmoduleLogDef p (n + 1) a (absDef_344 a c) + finrankSubmoduleLogDef p (n + 1) c (primeDef_194 a c) = sumPrimeDef p n a c / 2 := by
  have key : ∀ m, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1))) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absDef_344 a c (m + 1))) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) / 4 ∧
      primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeDef_194 a c m)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [primeIntegralPrimeDef_4, primeIntegralPrimeDef]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h, Pi.sub_apply, absDef_344]
        rw [ConvexMeasureNs838.convex_measure_eq_lem_1500]
        ring
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]
    · simp only [primeIntegralPrimeDef_4, primeIntegralPrimeDef]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem h, Pi.sub_apply, primeDef_194]
        rw [ConvexMeasureNs838.convex_measure_eq_lem_4214]
        ring
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, h]
  have h0 : primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a 0)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absDef_344 a c 0)) = 0 := by
    simp [absDef_344, primeIntegralPrimeDef_4]
  have hn : primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c n)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeDef_194 a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : primeDef_194 a c n = 0 := by
      funext μ
      simp [primeDef_194, h1, h2]
    simp [primeIntegralPrimeDef_4, h1, h3, AnalyticZeroFree.core_arithmetic_prop_lem_2]
  unfold finrankSubmoduleLogDef sumPrimeDef
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem zmod_eq_lem_564 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    primeZmodDef_20 S (n + 1) (absDef_344 a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        primeZmodDef_20 S (n + 1) (primeDef_194 a c) E₂ =
      primeZmodDef_20 S (n + 1) (absDef_344 a c) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (primeDef_194 a c) E₂ := by
  have h := zmod_eq_lem_432 S (convex_measure_eq_lem_1136 ha hc) (convex_measure_eq_lem_682 ha hc) 1
    (fun m μ _ => by simpa using zmod_le_lem_110 a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem zmod_eq_lem_1034 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (primeZmodDef_20 S (n + 1) a E₁ ⊞₂ primeZmodDef_20 S (n + 1) c E₂)
        (primeZmodDef_20 S (n + 1) (absDef_344 a c) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (primeDef_194 a c) E₂) ^ 2 = sumPrimeDef p n a c / 2 ∧
      dist (primeZmodDef_20 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ primeZmodDef_20 S (n + 1) c E₂)
        (primeZmodDef_20 S (n + 1) (absDef_344 a c) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (primeDef_194 a c) E₂) ^ 2 = sumPrimeDef p n a c / 2 := by
  have hc1 := ConvexMeasureNs838.convex_measure_exists_lem_366 hc (Nat.le_succ n)
  have hA := convex_measure_eq_lem_1136 ha hc
  have hC := convex_measure_eq_lem_682 ha hc
  constructor
  · rw [ConvexMeasureNs838.convex_measure_eq_of_zmod_lem_610 S ha hA hc1 hC hE, convex_measure_eq_lem_6136 ha hc]
  · rw [← zmod_eq_lem_564 S ha hc hE β κ,
      ConvexMeasureNs838.convex_measure_eq_of_zmod_lem_610 S ha hA hc1 hC (CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 hE β _), convex_measure_eq_lem_6136 ha hc]

private theorem zmod_le_lem_14 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * sumPrimeDef p n a c ≤
      dist (primeZmodDef_20 S (n + 1) a E₁ ⊞₂ primeZmodDef_20 S (n + 1) c E₂)
        (primeZmodDef_20 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ primeZmodDef_20 S (n + 1) c E₂) ^ 2 := by
  unfold sumPrimeDef
  exact AnalyticZeroFree.ConvexMeasureNs572.sum_zmod_le_lem_8 S ha hc hE β κ

theorem zmod_eq_lem_454 (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (primeZmodDef_20 S (n + 1) a E₁ ⊞₂ primeZmodDef_20 S (n + 1) c E₂)
        (primeZmodDef_20 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ primeZmodDef_20 S (n + 1) c E₂) =
      primeZmodDef_20 S (n + 1) (absDef_344 a c) E₁ ⊞₂ primeZmodDef_20 S (n + 1) (primeDef_194 a c) E₂ := by
  have h := zmod_eq_lem_1034 S ha hc hE β κ
  exact ConvexMeasureNs838.convex_measure_eq_lem_448 h.1 h.2 (zmod_le_lem_14 S ha hc hE β κ)

private def IsZmodZmodLtPred (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem convex_measure_lt_of_zmod_lem (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem convex_measure_eq_of_zmod_lem_268 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (IsZmodZmodLtPred n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (convex_measure_lt_of_zmod_lem n f t)

private theorem convex_measure_eq_of_zmod_lem_344 (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : IsZmodZmodLtPred n f t = IsZmodZmodLtPred n f' t') :
    f = f' ∧ t = t' := by
  have core_arithmetic_eq_lem_15176 := congrArg ZMod.val h
  rw [convex_measure_eq_of_zmod_lem_268, convex_measure_eq_of_zmod_lem_268] at core_arithmetic_eq_lem_15176
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem zmod_eq_lem_614 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : zmodZmodDef p n (IsZmodZmodLtPred n f t) = f := by
  unfold zmodZmodDef
  rw [convex_measure_eq_of_zmod_lem_268, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def zmodZmodDef_154 (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (IsZmodZmodLtPred n x.1.1 x.2.1, IsZmodZmodLtPred n x.1.2 x.2.2)

private theorem bij_eq_lem_22 (n : ℕ) : Function.Bijective (zmodZmodDef_154 (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [zmodZmodDef_154, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := convex_measure_eq_of_zmod_lem_344 n h.1
    obtain ⟨e₃, e₄⟩ := convex_measure_eq_of_zmod_lem_344 n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem convex_measure_prop_lem_20 {F₁ F₂ : towerBound → ZMod (p ^ n)} (hF : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F₁ F₂)) :
    ∃ E₁ E₂ : towerBound → ZMod (p ^ (n + 1)), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) ∧ zmodZmodDef p n ∘ E₁ = F₁ ∧ zmodZmodDef p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod p × ZMod p) hF.1
  have hX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F₁ F₂) T) := convex_measure_iff_lem_102.2 ⟨hF, hT, hi.symm⟩
  have hU := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.ofBijective _ (bij_eq_lem_22 (p := p) n))
  refine ⟨fun ω => IsZmodZmodLtPred n (F₁ ω) (T ω).1, fun ω => IsZmodZmodLtPred n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact zmod_eq_lem_614 n _ _
  · funext ω
    exact zmod_eq_lem_614 n _ _

private theorem convex_measure_eq_lem_552 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 n (absDef_344 a c) := by
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact matrix_eq_lem_2602 0
    | succ m => exact (matrix_eq_lem_2602 (m + 1)).min (((matrix_eq_lem_2602 (m + 1)).add (polynomial_rings_eq_of_matrix_lem_166 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (matrix_linear_eq_lem_2192 0 μ)
    | succ m =>
      exact min_le_min (matrix_linear_eq_lem_2192 (m + 1) μ) (by gcongr; exacts [matrix_linear_eq_lem_2192 (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact norm_abs_le_lem_50 0 hm
    | succ m =>
      funext μ
      simp [absDef_344, norm_abs_le_lem_50 (m + 1) hm]

private theorem convex_measure_eq_lem_3116 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 n (primeDef_194 a c) := by
  obtain ⟨matrix_eq_lem_2602, ⟨A, hA⟩, matrix_linear_eq_lem_2192, norm_abs_le_lem_50⟩ := ha
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (polynomial_rings_eq_of_matrix_lem_166 m).max (((matrix_eq_lem_2602 (m + 1)).add (polynomial_rings_eq_of_matrix_lem_166 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [matrix_linear_eq_lem_2192 (m + 1) μ, ac m μ])
  · funext μ
    simp [primeDef_194, zc m hm, norm_abs_le_lem_50 (m + 1) (by omega)]

private theorem convex_measure_eq_of_zmod_lem_352 {x : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) {L : towerBound → ZMod (p ^ (n + 1))} (hL : MatrixLinearNs1134 L)
    {F : towerBound → ZMod (p ^ n)} (hF : zmodZmodDef p n ∘ L = F) : primeZmodDef_20 S (n + 1) x L = primeZmodDef_20 S n x F := by
  rw [(convex_measure_eq_lem_5850 S hx (Nat.le_succ n) hL).2, hF]

theorem zmod_eq_lem_56 {F₁ F₂ : towerBound → ZMod (p ^ n)} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hF : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (primeZmodDef_20 S n a F₁ ⊞₂ primeZmodDef_20 S n c F₂)
        (primeZmodDef_20 S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ primeZmodDef_20 S n c F₂) =
      primeZmodDef_20 S n (absDef_344 a c) F₁ ⊞₂ primeZmodDef_20 S n (primeDef_194 a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := convex_measure_prop_lem_20 hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), zmodZmodDef p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => zmod_eq_lem_752 (Nat.le_succ n) y
  have hβ' : zmodZmodDef p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : zmodZmodDef p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : zmodZmodDef p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have h_coeff_eq_hyp_48 : zmodZmodDef p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : zmodZmodDef p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : zmodZmodDef p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [zmod_le_lem_42 (Nat.le_succ n), zmod_le_lem_74 (Nat.le_succ n), zmod_le_lem_74 (Nat.le_succ n), zmod_le_lem_74 (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := convex_measure_eq_lem_552 ha hc
  have hC := convex_measure_eq_lem_3116 ha hc
  have hs := (CoreArithmeticNs2898.core_arithmetic_eq_lem_11714 hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).computable_eq_lem_10
  have h := zmod_eq_lem_454 S (ConvexMeasureNs838.convex_measure_exists_lem_366 ha (Nat.le_succ n)) hc hE β' κ'
  rw [convex_measure_eq_of_zmod_lem_352 S ha hE.computable_eq_lem_10 h₁, convex_measure_eq_of_zmod_lem_352 S hc hE.snd h₂, convex_measure_eq_of_zmod_lem_352 S hA hE.computable_eq_lem_10 h₁,
    convex_measure_eq_of_zmod_lem_352 S hC hE.snd h₂] at h
  rw [convex_measure_eq_of_zmod_lem_352 S ha (by simpa only [mul_assoc] using hs) h_coeff_eq_hyp_48] at h
  exact h

end AnalyticZeroFree.Cone
