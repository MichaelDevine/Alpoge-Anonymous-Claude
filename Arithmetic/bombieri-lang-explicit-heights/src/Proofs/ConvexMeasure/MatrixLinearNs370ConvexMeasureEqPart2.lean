module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22
import Proofs.ConvexMeasure.ConvexMeasureNs534SetsConvexMeasureSets

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs534
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}
theorem convex_measure_eq_lem_220 {k : ℕ} (D : Data2 M k) (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : cardDef_78 N z R s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  rw [ConvexMeasureSetsNs.convex_measure_eq_lem_220 (nd := ⟨nd, inj_eq_lem_304 D hg⟩) hN]
  exact (artin_galois_eq_lem_7720 _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).convex_measure_eq_lem_3002.symm.trans (congrArg (convex_measure_eq_lem_3002 R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
omit [Infinite K] in
theorem convex_measure_prop_of_zmod_lem_98 [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    matrix_linear_exists_of_poly_lem p e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v ∧ (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v := by
  have up : (ConvexMeasureNs412.convexMeasureDef_12 K p).up e (linear_recurrence_le_lem (K := K) p v) = linear_recurrence_le_lem p v := by
    cases v with
    | infty => rfl
    | coe a => exact (artin_galois_eq_lem_1696 p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, matrix_linear_exists_of_poly_lem, ConvexMeasureNs412.abs_eq_lem_716, up], up⟩
theorem tendsto_mem_lem_6 : Tendsto (primeDef_116 (ConvexMeasureNs412.convexMeasureDef_12 K p) N z s) atTop (𝓝 (convexMeasureDef_844 p N z s)) := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_lem_2654, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8]
  exact tendsto_eq_lem_410 ..
theorem convex_measure_iff_lem_100 {R : ℕ} (hz : ∀ v ∈ N, ConvexMeasureNs836 (z v) R) : convexMeasureDef_844 p N z s = cardDef_78 N z R s := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_lem_220]
  exact convex_measure_eq_lem_668 _ _ _ _ fun v => hz _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 v)
theorem convex_measure_eq_lem_7620 {k : ℕ} (D : Data2 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : convexMeasureDef_844 p N z s = D.matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) := by
  have hR : ∀ v, D.R v ≤ D.PolynomialRingsNs1248 := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [convex_measure_iff_lem_100 p N z s (R := D.PolynomialRingsNs1248) fun v core_arithmetic_eq_lem_15176 => ?_, convex_measure_eq_lem_220 D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 core_arithmetic_eq_lem_15176
  exact hz i ▸ (D.int i).mono (hR i)
theorem convex_measure_eq_zero_lem_892 (h : ∀ v ∈ N, z v = z' v) : convexMeasureDef_844 p N z s = convexMeasureDef_844 p N z' s := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8]
  exact congrArg (convexMeasureDef_170 p _ · s) (funext fun v => h _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 v))
theorem convex_measure_eq_lem_1262 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    convexMeasureDef_844 p N' z s = convexMeasureDef_844 p N z s := by
  obtain ⟨e, he, off⟩ := (convex_measure_mem_lem_278 N).core_arithmetic_exists_lem_738 (convex_measure_mem_lem_278 N') h
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N').convex_measure_eq_of_prime_lem_8]
  exact convex_measure_eq_lem_7702 _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((convex_measure_mem_lem_278 N').convex_measure_mem_lem_12 w) (off w hw)
theorem sum_eq_zero_lem_60 : dist (convexMeasureDef_844 p N z s) (convexMeasureDef_844 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).sum_mem_lem_2]
  exact tendsto_sum_le_lem ..
theorem sum_eq_zero_lem_204 : convexMeasureDef_844 p N (fun _ => (0 : CoreArithmeticNs2402 M)) s = 0 := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, convex_measure_eq_lem_7702 p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, convex_measure_eq_zero_lem_1056]
theorem sum_le_lem_898 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) ≤ ∑ v ∈ N, norm_integral_eq_of_measurable_lem (z v) := by
  simpa only [sum_eq_zero_lem_204, norm_integral_eq_of_measurable_lem] using sum_eq_zero_lem_60 p N z (fun _ => 0) s
theorem sum_le_lem_424 (u : CoreArithmeticNs2402 M) : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) u ≤ tensorLiouvilleDef_126 (convexMeasureDef_844 p N z s) u := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).sum_mem_lem_2]
  exact cont_sum_le_lem_2 ..
theorem sum_mem_lem_2038 : (convexMeasureDef_844 p N z s).integrable_integral_eq_of_tendsto_lem = ∑ v ∈ N, (z v).integrable_integral_eq_of_tendsto_lem := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).sum_mem_lem_2, sum_eq_lem_1976]
theorem convex_measure_eq_lem_1486 (s' : OnePoint K) : (convexMeasureDef_844 p N z s).schemes_curves_eq_lem_2 = (convexMeasureDef_844 p N z s').schemes_curves_eq_lem_2 := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8]
  exact convex_measure_le_lem_2796 ..
theorem convex_measure_le_lem_3820 (s' : OnePoint K) : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s') :=
  (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (by rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, convex_measure_eq_lem_1486 p N z s s'])
theorem convex_measure_le_lem_1128 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (convexMeasureDef_844 p N z s).step a ≤ (convexMeasureDef_844 p N z' s).step a := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8]
  exact sum_le_lem_1322 _ _ _ _ _ (fun v => h _ ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 v)) a
theorem sum_mem_lem_660 (c : OnePoint K → ℝ) :
    convexMeasureDef_844 p N (fun v => (z v).convex_measure_eq_lem_126 (c v)) s = (convexMeasureDef_844 p N z s).convex_measure_eq_lem_126 (∑ v ∈ N, c v) := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).sum_mem_lem_2, sum_eq_lem_1100]
theorem inj_eq_lem_210 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : convexMeasureDef_844 p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], convex_measure_eq_lem_5808]
  rfl
theorem convex_measure_eq_lem_750 (a : OnePoint K) : convexMeasureDef_844 p {a} z s = z a := by
  rw [ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    convex_measure_eq_zero_lem_834]
  rfl
theorem convex_measure_eq_lem_3034 [DecidableEq (OnePoint K)] (e : ℕ) :
    convexMeasureDef_844 p (N.image (matrix_linear_exists_of_poly_lem p e)) (fun v => (p : ℝ≥0) ^ e • z ((ConvexMeasureNs412.convexMeasureDef_12 K p).up e v)) (matrix_linear_exists_of_poly_lem p e s) =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p N z s := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (N := N.image (matrix_linear_exists_of_poly_lem p e)) ((convex_measure_mem_lem_278 N).convex_measure_prop_lem_12 (convexMeasureDef_408 _ e)),
    ← tendsto_eq_lem_176 (K := K), ← convex_measure_eq_lem_7560]
  simp only [Function.Embedding.trans_apply, convexMeasureDef_408, Function.Embedding.coeFn_mk, ConvexMeasureNs412.abs_eq_lem_736]
theorem convex_measure_eq_of_zmod_lem_584 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => (p : ℝ≥0) ^ e • z v) (matrix_linear_exists_of_poly_lem p e s) =
      (p : ℝ≥0) ^ e • convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) z s := by
  classical
  have fixed : (C.map (linear_recurrence_le_lem p)).image (matrix_linear_exists_of_poly_lem p e) = C.map (linear_recurrence_le_lem (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (convex_measure_prop_of_zmod_lem_98 p e v).1
  rw [← convex_measure_eq_lem_3034, fixed]
  refine convex_measure_eq_zero_lem_892 _ _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [(convex_measure_prop_of_zmod_lem_98 p e c).2]
theorem convex_measure_eq_lem_5206 [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    convexMeasureDef_844 p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = convexMeasureDef_844 p N z s := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8,
    ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (N := N.image (γ • ·)) ((convex_measure_mem_lem_278 N).convex_measure_prop_lem_12 (MulAction.toPerm γ).toEmbedding),
    convex_measure_eq_lem_6838 p (cardDef_6 N) _ s γ fun _ => rfl]
  simp
theorem convex_measure_prop_lem_1358 {M' : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    convexMeasureDef_844 p N (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (z v)) s = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (convexMeasureDef_844 p N z s) := by
  rw [(convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, (convex_measure_mem_lem_278 N).convex_measure_eq_of_prime_lem_8, convex_measure_prop_lem_982]
end PlacedTensorLiouville.MatrixLinearNs370
