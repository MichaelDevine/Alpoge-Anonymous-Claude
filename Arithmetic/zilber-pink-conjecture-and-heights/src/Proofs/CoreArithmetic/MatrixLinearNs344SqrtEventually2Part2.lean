module
public import Proofs.CoreArithmetic.MatrixLinearNs344IntegerCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem sqrt_eventually_lem_2 (x : M.F) : dist (x.convex_measure_eq_lem_126 1) x = √M.mass_2 := by
  have h := abs_le_lem_16 (x.convex_measure_eq_lem_126 1) x
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_1172,
      FilteredRingGrading.convex_measure_eq_zero_lem_802] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ConvexMeasureNs826.sum_mem_lem_2074]
  congr 1
  ring

theorem core_arithmetic_le_lem_3574 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (convex_measure_eq_lem_3002 R z) z ≤ √M.mass_2 + 1 := by
  filter_upwards [(FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (convex_measure_eq_lem_3002 R z) (z.convex_measure_le_lem_8 R) ≤ √M.mass_2 := by
    rw [convex_measure_eq_lem_3002, dist_comm]
    exact (FilteredRingGrading.convex_measure_le_lem_3330 one_pos (z.convex_measure_le_lem_8 R)).trans_eq (one_mul _)
  linarith [dist_triangle (convex_measure_eq_lem_3002 R z) (z.convex_measure_le_lem_8 R) z, dist_comm z (z.convex_measure_le_lem_8 R)]

theorem core_arithmetic_le_lem_1542 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (norm_integral_eq_of_measurable_lem x ^ 2 - norm_integral_eq_of_measurable_lem y ^ 2) / 2 ≤ 4 * c * (norm_integral_eq_of_measurable_lem z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ norm_integral_eq_of_measurable_lem w := fun w => dist_nonneg
  have hx' : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem z + c := by unfold norm_integral_eq_of_measurable_lem; linarith [dist_triangle x z 0]
  have hy' : norm_integral_eq_of_measurable_lem z - 3 * c ≤ norm_integral_eq_of_measurable_lem y := by unfold norm_integral_eq_of_measurable_lem; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (norm_integral_eq_of_measurable_lem z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (norm_integral_eq_of_measurable_lem y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 M)

theorem core_arithmetic_le_lem_1224 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    matrixLinearDef_900 (S.G.suppSumProdDef H ⊓ S.CoreArithmeticNs3500 θ H) ≤ matrixLinearDef_900 (S.L₀.step (H * S.h)) - matrixLinearDef_900 (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, CoreArithmeticNs3500]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := convex_measure_eq_lem_6674 (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, convex_measure_eq_zero_lem_754] at hm
  linarith [tendsto_mono_exists_lem_2.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem core_arithmetic_eventually_lem_52 (hh : 0 < S.h) (ha : ∀ a, S.L₀.schemes_curves_eq_lem_2 {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 θ) N) ≤ ε := by
  have h_le_hyp_3184 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((FilteredRingGrading.tendsto_eq_lem_144 S.L₀).eventually (gt_mem_nhds h_le_hyp_3184)).and
    ((FilteredRingGrading.tendsto_eq_lem_144 S.L').eventually (gt_mem_nhds h_le_hyp_3184))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have h_eq_hyp_7904 : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (matrixLinearDef_900 (S.L₀.step (i * S.h)) - matrixLinearDef_900 (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (matrixLinearDef_900 (S.L₀.step (i * S.h)) - matrixLinearDef_900 (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (FilteredRingGrading.cont_eq_lem_342 S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds h_le_hyp_3184)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, matrixLinearDef_900 (S.G.suppSumProdDef i ⊓ S.CoreArithmeticNs3500 θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.core_arithmetic_le_lem_1224 hθ₀ i
  have h₁ : matrixLinearDef_900 (S.G.suppSumProdDef N) ≤ matrixLinearDef_900 (S.L₀.step n) := by
    rw [S.ge]; exact tendsto_mono_exists_lem_2.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : matrixLinearDef_900 (S.G.core_arithmetic_le_lem_36 (-N)) ≤ matrixLinearDef_900 (S.L'.step n) := by
    rw [S.lt]; exact tendsto_mono_exists_lem_2.monotone (S.L'.anti (by push_cast; linarith))
  change matrixLinearDef_900 (S.L₀.step n) < ε / 3 at hn₀
  change matrixLinearDef_900 (S.L'.step n) < ε / 3 at hn'
  linarith [sum_le_lem_1234 S.G (CoreArithmeticNs3500 := S.CoreArithmeticNs3500 θ) (T := N)]

variable [Infinite K]

def ArtinGaloisNs22 (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : MatrixLinearNs1560 M, dist (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem core_arithmetic_eventually_lem_128 (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.ArtinGaloisNs22 v Λ → ∀ᶠ R in atTop,
    (norm_integral_eq_of_measurable_lem (S.convexMeasureDef_462 hΛ R).x₁ ^ 2 - norm_integral_eq_of_measurable_lem ((S.convexMeasureDef_462 hΛ R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.mass_2 := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.mass_2 + 1) * (norm_integral_eq_of_measurable_lem S.L₁ + 2 * (2 * √M.mass_2 + 1)), fun Λ hΛ h_step_hyp_27026 hfix => ?_⟩
  filter_upwards [core_arithmetic_le_lem_3574 (Λ • S.L₀), core_arithmetic_le_lem_3574 (Λ • S.L₁),
    core_arithmetic_le_lem_3574 ((Λ • S.L').convex_measure_eq_lem_126 1)] with R h₀ h₁ h'
  have hf := hfix (S.convexMeasureDef_462 hΛ R)
  have e₀ : (S.convexMeasureDef_462 hΛ R).x₀ = convex_measure_eq_lem_3002 R (Λ • S.L₀) := rfl
  have e₁ : (S.convexMeasureDef_462 hΛ R).x₁ = convex_measure_eq_lem_3002 R (Λ • S.L₁) := rfl
  have e' : (S.convexMeasureDef_462 hΛ R).x' = convex_measure_eq_lem_3002 R ((Λ • S.L').convex_measure_eq_lem_126 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (convex_measure_eq_lem_3002 R ((Λ • S.L').convex_measure_eq_lem_126 1)) ((Λ • S.L').convex_measure_eq_lem_126 1) (Λ • S.L')
  have ha := sqrt_eventually_lem_2 (Λ • S.L')
  have hx : dist (S.convexMeasureDef_462 hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.mass_2 + 1 := by rw [e₁]; linarith
  have hy : dist ((S.convexMeasureDef_462 hΛ R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 v) (Λ • S.L₁) ≤ 3 * (2 * √M.mass_2 + 1) := by linarith
  have h_eq_hyp_8132 : (1 : ℝ) ≤ Λ := by exact_mod_cast h_step_hyp_27026
  refine (core_arithmetic_le_lem_1542 hx hy).trans ?_
  rw [convex_measure_eq_lem_6884]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.mass_2 + 1))) (sub_nonneg.2 h_eq_hyp_8132),
    (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem core_arithmetic_le_lem_5318 {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (core_arithmetic_eq_lem_15176 : v ≠ 0) (hfix : ∀ e, S.ArtinGaloisNs22 v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    ConvexMeasureNs2062.rel ((S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.core_arithmetic_eventually_lem_128 v
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, ConvexMeasureNs2062.rel ((S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        matrixLinearDef_900 (ArtinGaloisNs2700 S.G (S.CoreArithmeticNs3500 (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have h_le_hyp_14672 : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.combinatorics_graph_le_lem_2180 p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) matrix_eq_zero_lem_168 rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) core_arithmetic_eq_lem_15176
    have abs_exists_lem_488 := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right abs_exists_lem_488 (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have matrix_linear_eq_lem_7668 : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left matrix_linear_eq_lem_7668 hε]
  linarith [key m]

theorem convex_measure_eq_lem_1400 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.schemes_curves_eq_lem_2 {a} = 0) {v : K × K} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hfix : ∀ e, S.ArtinGaloisNs22 v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h_lt_hyp_1696 : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using h_lt_hyp_1696 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine ConvexMeasureNs2062.convex_measure_le_lem_1886 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.core_arithmetic_eventually_lem_52 hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using h_lt_hyp_1696 a⟩
  have zmodDef_48 := (FilteredRingGrading.tendsto_lt_lem_12 S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (zmodDef_48.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have h_step_hyp_37766 : matrixLinearDef_900 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < matrixLinearDef_900 (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have IsSumExistsPred28 : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [h_lt_hyp_1696 a])
  have core_arithmetic_exists_lem_630 : ConvexMeasureNs2062.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      matrixLinearDef_900 (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - matrixLinearDef_900 (S.L₁.step (β - n * S.h)) := by
    rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, sup_eq_left.2 IsSumExistsPred28]
    rfl
  have h_eq_hyp_6180 := ConvexMeasureNs2062.convex_measure_le_lem_2974 (((S.L₁.step β).matrixLinearDef_58 (S.G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.core_arithmetic_le_lem_5318 p hh core_arithmetic_eq_lem_15176 hfix n a β N, ha₁ (h_lt_hyp_1696 a).le]

end ConvexMeasureNs860
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
