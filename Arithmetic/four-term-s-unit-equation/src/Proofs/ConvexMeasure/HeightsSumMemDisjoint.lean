module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart9
public import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmod
import Proofs.CoreArithmetic.MatrixLinearNs370TwoMatrixLinearNs1366

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

section h_step_hyp_9614
open PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem sum_mem_of_disjoint_card_lem (hM : M.mass_2 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → CoreArithmeticNs2402 M) (h0 : ∀ v, (a v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (r v).integrable_integral_eq_of_tendsto_lem = 0 ∧ (q v).integrable_integral_eq_of_tendsto_lem = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • convexMeasureDef_844 p N' q v) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) +
        ∑ t ∈ N', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v)) -
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s) * (∑ t ∈ N', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N' q s)) ≤
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_844 p N (fun v => a v ⊞₂ r v) s) (convexMeasureDef_844 p N' q s) := by
  have hg := convex_measure_eq_lem_3984 p N' q
  have hh := convex_measure_eq_lem_3984 p N fun v => a v ⊞₂ r v
  have h_eq_hyp_9622 : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have h_ne_zero_hyp_416 : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (submoduleDef p N' q) (submoduleDef p N fun v => a v ⊞₂ r v) s
  rw [convex_measure_eq_lem_6696, convex_measure_eq_lem_6696] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X), CoreArithmeticNs3666.tensorLiouvilleDef_126 x y = CoreArithmeticNs3666.tensorLiouvilleDef_126 y x := fun x y => by
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_comm]; ring
  have self : ∀ x : CurveReduction p M, CoreArithmeticNs3666.tensorLiouvilleDef_126 x x = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x ^ 2 := fun x => by unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; simp
  rw [← convex_measure_ne_lem_92]
  have matrix_linear_eq_lem_5466 : (submoduleDef p N' q).matrix_linear_le_lem_12 ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (submoduleDef p N' q) * (∑ t ∈ N', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (submoduleDef p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 t (q t) (submoduleDef p N' q) ≤ ∑ t ∈ N', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (submoduleDef p N' q) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 (submoduleDef p N' q) t (q t) 0
        rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_968] at this
        unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem at *
        linarith
    unfold ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (submoduleDef p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • convexMeasureDef_844 p N' q v) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (submoduleDef p N' q) +
      ∑ t ∈ N', CoreArithmeticNs3666.tensorLiouvilleDef_126 (q t) (r v) ≤ ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 v (a v ⊞₂ r v) (submoduleDef p N' q) := fun v core_arithmetic_eq_lem_15176 => by
    have c₁ := convex_measure_le_of_card_lem p N' q (by omega) (Finset.disjoint_left.1 hd core_arithmetic_eq_lem_15176) ξ hξ h_ne_zero_hyp_416 (submoduleDef p N' q)
    have c₂ := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_2242 (submoduleDef p N' q) v (ξ⁻¹ • convexMeasureDef_844 p N' q v) (a v)
    have c₃ := ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (submoduleDef p N' q) v (a v) (r v)
    have c₄ := hg.le (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (r v)) (by unfold ConvexMeasureNs2026.ConvexMeasureNs1422.ConvexMeasureNs310; rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]; simp)
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.sum_le_lem_1438] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum core_arithmetic_eq_lem_15176
  unfold ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs at h₁
  rw [comm (convexMeasureDef_844 p N _ s)]
  linarith

open Classical in
theorem convex_measure_le_lem_2538 (hM : M.mass_2 = 1) (s t u : OnePoint K) (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p {s, t, u} z s) ^ 2 ≤
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (z s) (convexMeasureDef_844 p {s, t, u} z s) + CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t ⊞₂ z u) (convexMeasureDef_844 p {s, t, u} z s) := by
  have hh := convex_measure_eq_lem_3984 p {s, t, u} z
  have e := hh.eq
  unfold ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs at e
  rw [Finset.sum_insert (by simp [hst, artin_galois_eq_lem_9628]), Finset.sum_pair htu] at e
  have h₁ := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_3826 (submoduleDef p {s, t, u} z) s (z s)
  have h₂ := convex_measure_le_lem_668 p htu (z t) (z u) hh.fin
  have h₃ := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (submoduleDef p {s, t, u} z) (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (z t ⊞₂ z u)) s
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696] at h₃
  rw [convex_measure_eq_lem_6696] at h₁
  have comm : CoreArithmeticNs3666.tensorLiouvilleDef_126 (convexMeasureDef_844 p {s, t, u} z s) (z t ⊞₂ z u) = CoreArithmeticNs3666.tensorLiouvilleDef_126 (z t ⊞₂ z u) (convexMeasureDef_844 p {s, t, u} z s) := by
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126; rw [dist_comm]; ring
  rw [← convex_measure_ne_lem_92]
  linarith

open Classical in
noncomputable def det_eq_lem_342 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs2402 M :=
  convexMeasureDef_844 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem convex_measure_eq_lem_1164 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p y x z) :=
  CoreArithmeticContinuityNs.core_arithmetic_eq_lem_10136 (by simp) (by simp) (by simp) _
theorem convex_measure_eq_lem_370 (x y z : CoreArithmeticNs2402 M) : CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x z y) :=
  CoreArithmeticContinuityNs.core_arithmetic_eq_lem_13662 (by simp) (by simp) (by simp) _
end h_step_hyp_9614

open PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 in
theorem convex_measure_prop_lem_1516 {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : ConvexMeasureNs826.{0} K} (hM : M.mass_2 = 1)
    (z : Fin 4 → Fin 4 → CoreArithmeticNs2402 M) (hz : ∀ i j, z i j = z j i) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 1 ⊞₂ z 2 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 2 ⊞₂ z 1 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 1) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 2) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 0 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 1 2) ^ 2 +
        CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 1 3) ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z 2 3) ^ 2) ≤
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → CoreArithmeticNs2402 M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := CoreArithmeticContinuityNs.sum_zmod_le_lem_12 (det_eq_lem_342 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [CoreArithmeticContinuityNs.sum_zmod_eq_lem_22, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, convex_measure_eq_lem_370 2 (z 0 1) (z 1 2), convex_measure_eq_lem_370 2 (z 0 2),
    convex_measure_eq_lem_1164 2 (z 0 2) (z 2 3), convex_measure_eq_lem_1164 2 (z 0 3), convex_measure_eq_lem_370 2 (z 1 3), convex_measure_eq_lem_1164 2 (z 1 3)]
  linarith

end PlacedTensorLiouville.Heights
