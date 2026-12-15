module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884
public import Proofs.ConvexMeasure.ConvexMeasureNs1926ZmodNe4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34 ConvexMeasureNs1926
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem ConvexMeasureNs884.convex_measure_eq_lem_80 (γ : ConvexMeasureNs884 (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}
theorem ConvexMeasureNs34.ConvexMeasureNs92.convex_measure_eq_lem_3046 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (s) :
    dist (X.convex_measure_eq_lem_6218 s) (Y.convex_measure_eq_lem_6218 s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [abs_le_lem_16, abs_le_lem_16, convex_measure_eq_lem_1862, convex_measure_eq_lem_1862, h.convex_measure_eq_zero_lem_296]
  ring

namespace ConvexMeasureNs1978
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
def zmodZmodDef_78 (γ γ' : ConvexMeasureNs884 (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s ⊞₂ (B.convex_measure_ne_zero_lem_166 γ').convex_measure_eq_lem_6218 t
variable {s t u : OnePoint (ZMod p)}
theorem convex_measure_eq_lem_3872 (γ δ : ConvexMeasureNs884) (s) : (B.convex_measure_ne_zero_lem_166 (γ.add δ)).convex_measure_eq_lem_6218 s = (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s ⊞₂ (B.convex_measure_ne_zero_lem_166 δ).convex_measure_eq_lem_6218 s :=
  (B.add γ δ _ fun _ => rfl).convex_measure_eq_lem_6218 s
theorem convex_measure_eq_lem_6080 (c : ℝ≥0) (γ : ConvexMeasureNs884) (s) : (B.convex_measure_ne_zero_lem_166 (γ.smul c)).convex_measure_eq_lem_6218 s = c • (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s := by
  rw [(B.smul c γ _ fun _ => rfl).convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6080]
theorem convex_measure_eq_lem_6798 (γ : ConvexMeasureNs884) (s t) : B.zmodZmodDef_78 γ (.const 0) s t = (B.convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_6218 s := by
  rw [zmodZmodDef_78, (B.convex_measure_mem_lem_398 0).convex_measure_eq_lem_6218, ConvexMeasureNs34.convex_measure_eq_lem_6080, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
theorem convex_measure_eq_lem_2174 (γ γ' : ConvexMeasureNs884) (s t) : B.zmodZmodDef_78 γ' γ s t = B.zmodZmodDef_78 γ γ' t s := convex_measure_eq_lem_5090 _ _
theorem convex_measure_ne_lem_10 (c : ℝ≥0) (γ γ' : ConvexMeasureNs884) (s t) : B.zmodZmodDef_78 (γ.smul c) (γ'.smul c) s t = c • B.zmodZmodDef_78 γ γ' s t := by
  rw [zmodZmodDef_78, convex_measure_eq_lem_6080, convex_measure_eq_lem_6080, ← convex_measure_eq_lem_5054, zmodZmodDef_78]
theorem convex_measure_eq_lem_2156 (h : s ≠ t) (γ γ' δ δ' : ConvexMeasureNs884) :
    B.zmodZmodDef_78 (γ.add δ) (γ'.add δ') s t = B.zmodZmodDef_78 γ γ' s t ⊞₂ B.zmodZmodDef_78 δ δ' s t := by
  rw [zmodZmodDef_78, convex_measure_eq_lem_3872, convex_measure_eq_lem_3872, ConvexMeasureNs1122.convex_measure_eq_lem_4540 ((B.convex_measure_ne_zero_lem_166 δ).matrix_linear_eq_lem_6532 h) ((B.convex_measure_ne_zero_lem_166 δ').matrix_linear_eq_lem_6532 h.symm)
    (convex_measure_eq_lem_4784 (B.convex_measure_eq_lem_100 _ _) h) (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h) (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h.symm)
    (convex_measure_eq_lem_4784 (B.convex_measure_eq_lem_100 _ _) h.symm) (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h.symm), zmodZmodDef_78, zmodZmodDef_78]
private theorem convex_measure_eq_lem_2258 (h : s ≠ t) (γ γ' δ' : ConvexMeasureNs884) :
    B.zmodZmodDef_78 γ γ' s t ⊞₂ ((B.convex_measure_ne_zero_lem_166 δ').convex_measure_eq_lem_6218 s ⊞₂ (B.convex_measure_ne_zero_lem_166 γ').convex_measure_eq_lem_6218 s) = (B.convex_measure_ne_zero_lem_166 (γ.add δ')).convex_measure_eq_lem_6218 s := by
  rw [zmodZmodDef_78, convex_measure_eq_lem_3872, ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 ((B.convex_measure_ne_zero_lem_166 γ').matrix_linear_eq_lem_6532 h.symm) (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h.symm)
    (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h.symm)]
theorem integral_eq_lem_256 (h : s ≠ t) (γ γ' δ δ' : ConvexMeasureNs884) : dist (B.zmodZmodDef_78 γ γ' s t) (B.zmodZmodDef_78 δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have matrix_linear_eq_lem_3368 := (B.convex_measure_ne_zero_lem_166 (δ'.add γ')).matrix_linear_eq_lem_6532 h
  have par : ∀ η η', ConvexMeasureNs1122 ((B.convex_measure_ne_zero_lem_166 (δ'.add γ')).convex_measure_eq_lem_6218 s) ((B.convex_measure_ne_zero_lem_166 (δ'.add γ')).convex_measure_eq_lem_6218 t) (B.zmodZmodDef_78 η η' s t) :=
    fun η η' => ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (convex_measure_eq_lem_4784 (B.convex_measure_eq_lem_100 _ _) h) (convex_measure_ne_lem_118 (B.convex_measure_eq_lem_100 _ _) h)
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_7224 matrix_linear_eq_lem_3368 (par γ γ') (par δ δ'), convex_measure_eq_lem_3872, B.convex_measure_eq_lem_2258 h, convex_measure_eq_lem_5090 ((B.convex_measure_ne_zero_lem_166 δ').convex_measure_eq_lem_6218 s),
    B.convex_measure_eq_lem_2258 h, (B.convex_measure_eq_lem_100 _ _).convex_measure_eq_lem_3046, (B.integral_eq_lem_174 _ _).1]
  congr 2 with μ
  simp only [ConvexMeasureNs884.add, NNReal.coe_add]
  ring
theorem convex_measure_lt_of_integral_lem (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : ConvexMeasureNs884} {ε : ℝ} (hε : 0 < ε)
    (sum_ne_zero_of_abs_lem : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.zmodZmodDef_78 γ γ' s t) (B.zmodZmodDef_78 δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.convex_measure_eq_lem_80 hm).sub (γ'.convex_measure_eq_lem_80 hm)).sub ((δ.convex_measure_eq_lem_80 hm).sub (δ'.convex_measure_eq_lem_80 hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.integral_eq_lem_256 h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt sum_ne_zero_of_abs_lem).trans (by nlinarith [sq_pos_of_pos hε]))
theorem convex_measure_eq_lem_7646 (h : s ≠ t) {γ γ' δ δ' : ConvexMeasureNs884} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.zmodZmodDef_78 γ γ' s t = B.zmodZmodDef_78 δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.integral_eq_lem_256 h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem convex_measure_eq_lem_4844 (hst : s ≠ t) (artin_galois_eq_lem_9628 : s ≠ u) (htu : t ≠ u) (γ γ' : ConvexMeasureNs884) :
    B.zmodZmodDef_78 γ γ' s t ⊞₂ B.zmodZmodDef_78 γ γ' s u = (2 : ℝ≥0) • (B.convex_measure_ne_zero_lem_166 (γ.convexMeasureDef_20 γ')).convex_measure_eq_lem_6218 s := by
  have diff : ∀ μ, γ.1 μ + (γ'.convexMeasureDef_20 γ).1 μ = (γ.convexMeasureDef_20 γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have matrix_linear_eq_zero_lem_1342 : convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (γ.convexMeasureDef_20 γ')) (B.convex_measure_ne_zero_lem_166 (γ'.convexMeasureDef_20 γ)) = 0 := by
    rw [B.integral_eq_lem_164]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : ConvexMeasureNs1122 ((B.convex_measure_ne_zero_lem_166 (γ'.convexMeasureDef_20 γ)).convex_measure_eq_lem_6218 t) ((B.convex_measure_ne_zero_lem_166 (γ'.convexMeasureDef_20 γ)).convex_measure_eq_lem_6218 u) ((B.convex_measure_ne_zero_lem_166 (γ.convexMeasureDef_20 γ')).convex_measure_eq_lem_6218 s) := by
    rw [ConvexMeasureNs1122, (B.convex_measure_eq_lem_100 _ _).convex_measure_eq_zero_lem_98 matrix_linear_eq_zero_lem_1342, (B.convex_measure_eq_lem_100 _ _).convex_measure_eq_zero_lem_98 matrix_linear_eq_zero_lem_1342, add_zero]
  rw [B.convex_measure_eq_lem_7646 hst diff, B.convex_measure_eq_lem_7646 artin_galois_eq_lem_9628 diff, zmodZmodDef_78, zmodZmodDef_78,
    ConvexMeasureNs1122.core_arithmetic_eq_lem_22466 ((B.convex_measure_ne_zero_lem_166 _).matrix_linear_eq_lem_6532 htu) par par, ← one_add_one_eq_two, ← convex_measure_mem_lem_142, _root_.one_smul]
end ConvexMeasureNs1978

end PlacedTensorLiouville.MatrixLinearNs370
