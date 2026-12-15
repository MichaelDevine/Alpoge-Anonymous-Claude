module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumZmodZmod

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart15
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618
@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {PolynomialRingsNs2078 : WittSubspaceNs1120 D} {n : ℕ}
  {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CombinatoricsGraphNs16}
  {G : Subgroup convexMeasureDef_312} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_eq_hyp_66 ζ : ℝ}

open Classical in
def zmodPrimeDef_16 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup convexMeasureDef_312) {k : ℕ} (x : Fin k → (Bool × Fin H') × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))


open Classical in
private theorem convex_measure_eq_of_zmod_lem_644 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : zmodZmodDef_270 N d m μ = zmodZmodDef_270 N d' m μ := by
  unfold zmodZmodDef_270
  congr 1
  have hl := abs_sum_eq_zero_lem_14 N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by simp [h v core_arithmetic_eq_lem_15176]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem convex_measure_eq_of_zmod_lem_230 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : sumZmodZmodDef_20 N d m μ = sumZmodZmodDef_20 N d' m μ := by
  unfold sumZmodZmodDef_20
  rw [Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176]]

open Classical in
private theorem convex_measure_eq_of_inj_zmod_lem_8 (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    sumIntegralZmodDef (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) t lam e om n =
      primeZmodDef_24 p n (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x)
        (AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ) x)
        (AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (convexMeasureDef_882 t lam e om n i ν - convexMeasureDef_290 t lam e om n i ν) with hg
  set a := AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ) x with ha
  set c := AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ) x with hc
  have matrix_linear_exists_lem_288 : ∀ m μ, ∀ v ∈ AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x, g v m μ = (a - c) v m μ := by
    intro m μ v core_arithmetic_eq_lem_15176
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176
    simp only [hg, ha, hc, Pi.sub_apply, AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, zmodZmodDef_270 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) g m μ = zmodZmodDef_270 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) (a - c) m μ :=
    fun m μ => convex_measure_eq_of_zmod_lem_644 (matrix_linear_exists_lem_288 m μ)
  have hI : ∀ m μ, sumZmodZmodDef_20 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) g m μ = sumZmodZmodDef_20 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) (a - c) m μ :=
    fun m μ => convex_measure_eq_of_zmod_lem_230 (matrix_linear_exists_lem_288 m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, (1 / 2 : ℝ) * ((zmodZmodDef_270 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) g m μ : ℝ) ^ 2 -
      (sumZmodZmodDef_20 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) g m μ : ℝ) ^ 2) ∂zmodDef_38 p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in matrix_linear_eq_lem_80 p, ((zmodZmodDef_270 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) (a - c) m μ : ℝ) ^ 2 -
      (sumZmodZmodDef_20 (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 x) (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem card_zmod_le_of_sum_lem_2 (h_le_hyp_7664 : p ≤ Y + H') (h_le_hyp_15006 : H' ≤ p) (prop_fld_1074 : Y ≤ p) [NeZero H'] (v : OnePoint (ZMod p)) :
    ∑ θ : (Bool × Fin H') × G,
      (if (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) := by
  have hB : ((Finset.univ.filter fun b : Bool × Fin H' =>
      (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
        Fintype.card (Bool × Fin H') ≤ 1 / H' := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun b : Bool × Fin H' =>
          (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    | coe c => simpa only [OnePoint.coe_eq_coe] using CombinatoricsGraphNs822.card_zmod_le_lem_8 prop_fld_1074 h_le_hyp_7664 h_le_hyp_15006 c
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Bool × Fin H', (Fintype.card G : ℝ) *
        (if (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun b : Bool × Fin H' =>
          (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card (Bool × Fin H') := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem log_le_lem_198 [NeZero H'] (F : ConvexMeasureNs2056 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_eq_hyp_66 ζ) :
    (𝔼 x : Fin k → (Bool × Fin H') × G, if IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x then
        sumIntegralZmodDef (zmodPrimeDef_16 p Y H' G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 / H') := by
  classical
  have hμ1 : ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(AnalyticZeroFree.Cone.convex_measure_le_lem_700 F.hw hμ).1.le, (AnalyticZeroFree.Cone.convex_measure_le_lem_700 F.hw hμ).2⟩
  have matrix_linear_exists_lem_1318 : 0 ≤ t := le_trans zero_le_one F.ht
  have core_arithmetic_eq_lem_3242 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((convexMeasureDef_882 t lam e om n m μ - convexMeasureDef_290 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := convex_measure_lt_lem_294 F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (AnalyticZeroFree.CoreArithmeticNs2462.artin_galois_mem_lem_792 (convex_measure_prop_lem_416 F.hyps hμ0) m hm).2
      unfold AnalyticZeroFree.CoreArithmeticNs2462.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : convexMeasureDef_882 t lam e om n m μ = 0 := by
        rw [(convex_measure_prop_lem_1036 F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ matrix_linear_eq_lem_80 p,
      (((fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
    simpa using mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_3242 m μ hμ) matrix_linear_exists_lem_1318
  have hl : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.log_abs_sum_mem_lem_4]; simp
  have combinatorics_graph_ne_zero_lem_98 : lam ≤ 2 * p := by
    rw [F.hyps.log_abs_sum_mem_lem_4]
    have := F.core_arithmetic_eq_lem_17526
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((convex_measure_prop_lem_1036 F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((convex_measure_prop_lem_1036 F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card ((Bool × Fin H') × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card ((Bool × Fin H') × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : (Bool × Fin H') × G,
      (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have h_le_hyp_7664 : p ≤ Y + H' := by
    have h1 : (p : ℝ) ≤ Y + H' := by
      have := F.card_le_fld_18; have := F.hζ; have h0 : (0 : ℝ) ≤ H' := Nat.cast_nonneg H'
      nlinarith
    exact_mod_cast h1
  have h_le_hyp_15006 : H' ≤ p := by have := F.prop_fld_782; omega
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : (Bool × Fin H') × G,
      (if (fun (_ : Fin k) (θ : (Bool × Fin H') × G) =>
          (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : (Bool × Fin H') × G) =>
          (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ 1 / (H' : ℝ) :=
    fun i v => card_zmod_le_of_sum_lem_2 h_le_hyp_7664 h_le_hyp_15006 F.prop_fld_1074 v
  have key := AnalyticZeroFree.ConvexMeasureNs60.sum_prop_of_measurable_lem
    (fun (_ : Fin k) (θ : (Bool × Fin H') × G) => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : (Bool × Fin H') × G) => (Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹)
    hπ (by positivity) hρ n _ _ hA hC hμ1 hd hl combinatorics_graph_ne_zero_lem_98
  have matrix_linear_exists_lem_288 : ∀ x : Fin k → (Bool × Fin H') × G,
      (if IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x then sumIntegralZmodDef (zmodPrimeDef_16 p Y H' G x) t lam e om n
        else 0) ≤
      (if Function.Injective (fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        primeZmodDef_24 p n (AnalyticZeroFree.ConvexMeasureNs60.polynomial_rings_exists_lem_592 fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_882 t lam e om n m μ)
            fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (AnalyticZeroFree.ConvexMeasureNs60.IsSumZmodZmodMemPred (fun _ : Fin k => fun m μ => t.toNNReal * convexMeasureDef_290 t lam e om n m μ)
            fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : IsInjMemPred4 (primeDef_26 p Y H' G) (IsAbsZmodPrimeExistsPred p H' k) x
    · have hinj : Function.Injective (fun j => (((CombinatoricsGraphNs822.coreArithmeticDef_22 Y H' (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, primeDef_26]; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (convex_measure_eq_of_inj_zmod_lem_8 _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_le_of_zmod_lem_86 (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → (Bool × Fin H') × G) → ℝ, (𝔼 x : Fin k → (Bool × Fin H') × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card ((Bool × Fin H') × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end AnalyticZeroFree
