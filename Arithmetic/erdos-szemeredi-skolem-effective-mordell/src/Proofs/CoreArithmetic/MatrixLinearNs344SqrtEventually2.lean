module

public import Proofs.CoreArithmetic.MatrixLinearNs344IntegerCoreArithmeticEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem sqrt_eventually_lem_2 (x : M.F) : dist (x.convex_measure_eq_lem_126 1) x = √M.mass_2 := by
  rw [← Real.sqrt_sq dist_nonneg, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708,
    FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_zero_lem_802]
  congr 1
  rw [show PlacedTensorLiouville.mass_2 (M.Sub Unit) = M.mass_2 from rfl]
  ring

theorem core_arithmetic_le_lem_3574 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (convex_measure_eq_lem_3002 R z) z ≤ √M.mass_2 + 1 := by
  filter_upwards [(FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).eventually_le_const one_pos] with R hR
  refine (dist_triangle_left _ _ (z.convex_measure_le_lem_8 R)).trans (add_le_add ?_ (by rwa [dist_comm]))
  exact (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans_eq (one_mul _)

theorem core_arithmetic_le_lem_1542 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (norm_integral_eq_of_measurable_lem x ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2) / 2 ≤ 4 * c * (norm_integral_eq_of_measurable_lem z + 2 * c) := by
  have h₁ : norm_integral_eq_of_measurable_lem x ≤ dist x z + norm_integral_eq_of_measurable_lem z := dist_triangle x z 0
  have h₂ : norm_integral_eq_of_measurable_lem y ≤ dist y z + norm_integral_eq_of_measurable_lem z := dist_triangle y z 0
  have h₃ : norm_integral_eq_of_measurable_lem z ≤ dist y z + norm_integral_eq_of_measurable_lem y := dist_comm y z ▸ dist_triangle z y 0
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h₄ : (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y) * (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y) ≤ 4 * c * (2 * norm_integral_eq_of_measurable_lem z + 4 * c) :=
    mul_le_mul (by linarith) (by linarith) (add_nonneg (convex_measure_eq_zero_lem_728 x) (convex_measure_eq_zero_lem_728 y)) (by positivity)
  linarith

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 M)

theorem core_arithmetic_le_lem_1224 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    matrixLinearDef_900 (S.G.suppSumProdDef H ⊓ S.CoreArithmeticNs3500 θ H) ≤ matrixLinearDef_900 (S.L₀.step (H * S.h)) - matrixLinearDef_900 (S.L₀.step (H * S.h + θ)) := by
  have h := convex_measure_eq_lem_6674 (S.G.suppSumProdDef H ⊓ S.CoreArithmeticNs3500 θ H) (S.L₀.step (H * S.h + θ))
  have bot : S.G.suppSumProdDef H ⊓ S.CoreArithmeticNs3500 θ H ⊓ S.L₀.step (H * S.h + θ) = ⊥ := by
    rw [inf_assoc, inf_comm (S.CoreArithmeticNs3500 θ H), CoreArithmeticNs3500, (S.compl _).inf_eq_bot, inf_bot_eq]
  have le : S.G.suppSumProdDef H ⊓ S.CoreArithmeticNs3500 θ H ⊔ S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) :=
    sup_le (inf_le_left.trans (S.ge H).le) (S.L₀.anti (by linarith))
  rw [bot, convex_measure_eq_zero_lem_754] at h
  linarith [core_arithmetic_le_lem_1328 le]

theorem core_arithmetic_eventually_lem_52 (hh : 0 < S.h) (ha : ∀ a, S.L₀.schemes_curves_eq_lem_2 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 θ) N) ≤ ε := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, h₀, h'⟩ := (((FilteredRingGrading.tendsto_eq_lem_144 S.L₀).eventually_le_const h3).and
    ((FilteredRingGrading.tendsto_eq_lem_144 S.L').eventually_le_const h3)).exists
  obtain ⟨N, hN⟩ := exists_nat_ge (n / S.h)
  have hN : (n : ℝ) ≤ N * S.h := (div_le_iff₀ hh).1 hN
  have lim : Tendsto (fun θ : ℝ => ∑ H ∈ Finset.Ico (-N : ℤ) N,
      (matrixLinearDef_900 (S.L₀.step (H * S.h)) - matrixLinearDef_900 (S.L₀.step (H * S.h + θ)))) (𝓝 0) (𝓝 (∑ _H ∈ Finset.Ico (-N : ℤ) N, 0)) := by
    refine tendsto_finsetSum _ fun H _ => ?_
    have : Tendsto (fun θ : ℝ => H * S.h + θ) (𝓝 0) (𝓝 (H * S.h)) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (H * S.h)
    have := ((S.L₀.cont_eq_lem_342 (ha _)).tendsto.comp this).const_sub (val (S.L₀.step (H * S.h)))
    rwa [sub_self] at this
  rw [Finset.sum_const_zero] at lim
  refine ⟨N, (lim.eventually_le_const h3).mono fun θ hθ h => (sum_le_lem_1234 _).trans ?_⟩
  have t₀ : matrixLinearDef_900 (S.G.suppSumProdDef N) ≤ ε / 3 := by
    rw [S.ge]; exact (core_arithmetic_le_lem_1328 (S.L₀.anti (by simpa using hN))).trans h₀
  have t' : matrixLinearDef_900 (S.G.core_arithmetic_le_lem_36 (-N)) ≤ ε / 3 := by
    rw [S.lt]; exact (core_arithmetic_le_lem_1328 (S.L'.anti (by simpa using hN))).trans h'
  linarith [Finset.sum_le_sum fun H (_ : H ∈ Finset.Ico (-N : ℤ) N) => S.core_arithmetic_le_lem_1224 h H]

variable [Infinite K]

def ArtinGaloisNs22 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : MatrixLinearNs1560 M, dist (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem core_arithmetic_eventually_lem_128 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.ArtinGaloisNs22 v Λ → ∀ᶠ R in atTop,
    (norm_integral_eq_of_measurable_lem (S.convexMeasureDef_462 hΛ R).x₁ ^ 2 - norm_integral_eq_of_measurable_lem ((S.convexMeasureDef_462 hΛ R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) ^ 2) / 2 ≤ E * Λ := by
  set c : ℝ := 2 * √M.mass_2 + 1 with hc
  have μ := Real.sqrt_nonneg M.mass_2
  refine ⟨4 * c * (norm_integral_eq_of_measurable_lem S.L₁ + 2 * c), fun Λ hΛ h₁ hfix => ?_⟩
  filter_upwards [core_arithmetic_le_lem_3574 (Λ • S.L₀), core_arithmetic_le_lem_3574 (Λ • S.L₁),
    core_arithmetic_le_lem_3574 ((Λ • S.L').convex_measure_eq_lem_126 1)] with R d₀ d₁ d'
  have d'' := dist_triangle (convex_measure_eq_lem_3002 R ((Λ • S.L').convex_measure_eq_lem_126 1)) ((Λ • S.L').convex_measure_eq_lem_126 1) (Λ • S.L')
  rw [sqrt_eventually_lem_2] at d''
  have hx : dist (S.convexMeasureDef_462 hΛ R).x₁ (Λ • S.L₁) ≤ c := d₁.trans (by linarith)
  have hy : dist ((S.convexMeasureDef_462 hΛ R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) (Λ • S.L₁) ≤ 3 * c :=
    (hfix _).trans ((add_le_add (add_le_add d₀ d₁) d'').trans (by linarith))
  refine (core_arithmetic_le_lem_1542 hx hy).trans ?_
  have : (1 : ℝ) ≤ Λ := h₁
  rw [convex_measure_eq_lem_6884, mul_assoc (4 * c)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem core_arithmetic_le_lem_5318 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hfix : ∀ e, S.ArtinGaloisNs22 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ConvexMeasureNs2062.rel ((S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 (1 / p ^ (j + a))) N) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨E, hE⟩ := S.core_arithmetic_eventually_lem_128 v
  have lim : Tendsto (fun b : ℕ => E * p ^ (j + a) / (p : ℝ) ^ b + matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 (1 / p ^ (j + a))) N)) atTop
      (𝓝 (0 + _)) := ((tendsto_pow_atTop_atTop_of_one_lt hp').const_div_atTop _).add_const _
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun b => ?_
  have hΛ : (p : ℝ≥0) ^ (j + a + b) ≠ 0 := by positivity
  have mul : Tendsto (fun k : ℕ => p ^ (a + b) * (p ^ n * k)) atTop atTop :=
    (tendsto_id.const_mul_atTop' (by positivity)).const_mul_atTop' (by positivity)
  have int : ∀ c : ℤ, ∀ᶠ R : ℕ in atTop, c ≤ R := fun c => tendsto_natCast_atTop_atTop.eventually_ge_atTop c
  obtain ⟨k, hk, hN, hβ⟩ := (mul.eventually ((hE _ hΛ (one_le_pow₀ (by exact_mod_cast hp.le)) (hfix _)).and
    ((int ((p ^ (a + b) : ℕ) * N)).and (int (|⌊((p : ℝ≥0) ^ (j + a + b) : ℝ≥0) * β⌋| + 2 * (p ^ b : ℕ) +
      (p ^ (a + b) * n : ℕ)))))).exists
  refine (S.combinatorics_graph_le_lem_2180 p hΛ (θ := 1 / p ^ (j + a)) ?_ ?_ (by positivity) (Nat.pow_le_pow_right hp.le (by omega))
    (Nat.lt_pow_self hp) rfl hN hβ core_arithmetic_eq_lem_15176).trans (add_le_add ?_ le_rfl)
  · rw [hh]; push_cast; field_simp; ring
  · push_cast; field_simp; ring
  · refine (div_le_div_of_nonneg_right hk (by positivity)).trans_eq ?_
    push_cast; field_simp; ring

theorem convex_measure_eq_lem_1400 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.schemes_curves_eq_lem_2 {a} = 0) {v : K × K} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hfix : ∀ e, S.ArtinGaloisNs22 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun a => Nat.le_add_left a j) tendsto_id)).const_div_atTop 1
  rw [S.L₁.left (β - n * S.h)]
  refine le_iInf₂ fun γ hγ => ConvexMeasureNs2062.convex_measure_le_lem_1886 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.core_arithmetic_eventually_lem_52 (by rw [hh]; positivity) ha hε
  obtain ⟨a, h₁, h₂⟩ := ((lim.eventually hN).and (lim.eventually_le_const (sub_pos.2 (Set.mem_Iio.1 hγ)))).exists
  rw [zero_add]
  exact (ConvexMeasureNs2062.convex_measure_le_lem_3936 _ (S.L₁.anti (by linarith))).trans
    ((S.core_arithmetic_le_lem_5318 p hh core_arithmetic_eq_lem_15176 hfix n a β N).trans (h₁ (by positivity)))

end ConvexMeasureNs860
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
