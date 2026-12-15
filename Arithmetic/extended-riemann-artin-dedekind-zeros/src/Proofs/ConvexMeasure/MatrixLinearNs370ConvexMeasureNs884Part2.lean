module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs264ConvexMeasureMemPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

def ConvexMeasureNs884 {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace ConvexMeasureNs884
variable {p : ℕ}
private theorem core_arithmetic_eq_lem_244 {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : ConvexMeasureNs884 (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem measurable_eq_lem_54 (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, core_arithmetic_eq_lem_244 c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : ConvexMeasureNs884 (p := p) := ⟨fun _ => c, measurable_eq_lem_54 c⟩
theorem measurable_eq_lem_214 (γ γ' : ConvexMeasureNs884 (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, core_arithmetic_eq_lem_244 (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_eq_lem_214 γ γ'⟩
theorem measurable_eq_lem_108 (c : ℝ≥0) (γ : ConvexMeasureNs884 (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, core_arithmetic_eq_lem_244 (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_eq_lem_108 c γ⟩
theorem measurable_eq_lem_152 (γ γ' : ConvexMeasureNs884 (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, core_arithmetic_eq_lem_244 C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def convexMeasureDef_20 (γ γ' : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_eq_lem_152 γ γ'⟩
def logPrimeDef_8 (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_eq_of_prime_lem [Fact p.Prime] (γ : ConvexMeasureNs884 (p := p)) :
    Measurable (fun μ => (logPrimeDef_8 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (logPrimeDef_8 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, core_arithmetic_eq_lem_244 (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold logPrimeDef_8 Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold logPrimeDef_8
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (CoreArithmeticNs264.convex_measure_mem_lem_12 (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def primePrimeDef_2 [Fact p.Prime] (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := ⟨_, measurable_eq_of_prime_lem γ⟩
def primePrimeDef_36 [Fact p.Prime] (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := γ.primePrimeDef_2.convexMeasureDef_20 (γ.smul ((p + 1) / 2))
def primeDef_106 [Fact p.Prime] (γ : ConvexMeasureNs884 (p := p)) : ConvexMeasureNs884 (p := p) := (γ.smul ((p + 1) / 2)).convexMeasureDef_20 γ.primePrimeDef_2
def integralDef_32 (γ : ConvexMeasureNs884 (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - logPrimeDef_8 p (γ.1 μ) μ) ^ 2 ∂m
end ConvexMeasureNs884
def IsPrimeAbsZmodEqZeroPred (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | ConvexMeasureNs884.logPrimeDef_8 p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
structure ConvexMeasureNs1978 (X : ConvexMeasureNs34 a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  convex_measure_ne_zero_lem_166 : ConvexMeasureNs884 (p := p) → ConvexMeasureNs34 a
  add : ∀ γ γ' h_step_hyp_36504 : ConvexMeasureNs884, (∀ μ, h_step_hyp_36504.1 μ = γ.1 μ + γ'.1 μ) → (convex_measure_ne_zero_lem_166 γ).ConvexMeasureNs1172 (convex_measure_ne_zero_lem_166 γ') (convex_measure_ne_zero_lem_166 h_step_hyp_36504)
  smul : ∀ (c : ℝ≥0) (γ γ' : ConvexMeasureNs884), (∀ μ, γ'.1 μ = c * γ.1 μ) → (convex_measure_ne_zero_lem_166 γ').Eqv (c • convex_measure_ne_zero_lem_166 γ)
  integral_eq_lem_164 : ∀ γ γ', (convex_measure_ne_zero_lem_166 γ).convex_measure_eq_lem_828 (convex_measure_ne_zero_lem_166 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (convex_measure_ne_zero_lem_166 (.const 1)).Eqv X
  prop_fld_442 : ∀ (I : Set ℝ) (γ : ConvexMeasureNs884), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (convex_measure_ne_zero_lem_166 γ).ConvexMeasureNs1760
namespace ConvexMeasureNs1978
open ConvexMeasureNs34 ConvexMeasureNs1426
variable {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
theorem convex_measure_eq_lem_100 (γ γ') : ConvexMeasureNs92 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem convex_measure_mem_lem_398 (l : ℝ≥0) : (B.convex_measure_ne_zero_lem_166 (.const l)).Eqv (l • X) :=
  tensor_liouville_eq_lem_122 (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (convex_measure_eq_lem_2526 B.one l)
theorem integrable_prime_eq_zero_lem_2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem integral_eq_lem_408 {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.integrable_prime_eq_zero_lem_2.mono h)
theorem convex_measure_eq_lem_80 (γ : ConvexMeasureNs884 (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem integrable_abs_integral_eq_lem (γ γ' : ConvexMeasureNs884 (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.convex_measure_eq_lem_80 γ).integrable_mul (B.convex_measure_eq_lem_80 γ')
theorem integral_eq_lem_58 (s t : ℝ) (γ γ' : ConvexMeasureNs884 (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ) + t ^ 2 * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ') (B.convex_measure_ne_zero_lem_166 γ') -
      2 * s * t * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') := by
  have i := fun γ γ' => (B.integrable_abs_integral_eq_lem γ γ').const_mul
  simp only [B.integral_eq_lem_164, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem integral_eq_lem_212 (γ γ' : ConvexMeasureNs884 (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ) + convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ') (B.convex_measure_ne_zero_lem_166 γ') - 2 * convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') := by
  simpa using B.integral_eq_lem_58 1 1 γ γ'
theorem integral_eq_lem_174 (γ γ') :
    dist ((B.convex_measure_ne_zero_lem_166 γ).f 0) ((B.convex_measure_ne_zero_lem_166 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.convex_measure_ne_zero_lem_166 γ).h 0) ((B.convex_measure_ne_zero_lem_166 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [core_arithmetic_ne_zero_lem_806 (B.convex_measure_eq_lem_100 γ γ'), and_self, convex_measure_eq_lem_7076, B.integral_eq_lem_212]
theorem convex_measure_mem_lem_38 {γ γ' : ConvexMeasureNs884} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') := by
  refine convex_measure_eq_zero_lem_1112 (B.convex_measure_eq_lem_100 γ γ') (le_of_eq ?_)
  rw [← B.integral_eq_lem_212]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem convex_measure_prop_lem_230 {γ γ' h_step_hyp_36504 : ConvexMeasureNs884} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_hyp_36504.1 μ = γ.1 μ + γ'.1 μ) :
    ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') (B.convex_measure_ne_zero_lem_166 h_step_hyp_36504) :=
  convex_measure_prop_lem_126 (B.add γ γ' (.add γ γ') fun _ => rfl) (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _)
    (B.convex_measure_mem_lem_38 (B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => (h μ hμ).symm))
theorem convex_measure_prop_lem_640 {c : ℝ≥0} {γ γ' : ConvexMeasureNs884} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.convex_measure_ne_zero_lem_166 γ') (c • B.convex_measure_ne_zero_lem_166 γ) :=
  tensor_liouville_eq_lem_122 (B.convex_measure_mem_lem_38 (γ' := γ.smul c) (B.integrable_prime_eq_zero_lem_2.mono h)) (B.smul c γ _ fun _ => rfl)
theorem convex_measure_eq_lem_20 {γ γ' : ConvexMeasureNs884} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ') :=
  ⟨B.convex_measure_ne_zero_lem_166 (γ'.convexMeasureDef_20 γ), B.convex_measure_prop_lem_230 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def core_arithmetic_eq_of_matrix_lem_476 (γ γ' : ConvexMeasureNs884 (p := p)) (i : ℕ) : M.F := (B.convex_measure_ne_zero_lem_166 γ).f i ⊞₂ (B.convex_measure_ne_zero_lem_166 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem convex_measure_eq_zero_lem_492 {A C : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 A C) (i : ℕ) :
    tensorLiouvilleDef_126 (A.f i) (C.h i) = -convex_measure_eq_lem_828 A C := by rw [h.integral_eq_lem_466 (convex_measure_eq_lem_5268 i) (matrix_linear_ne_zero_lem i)]; simp
theorem convex_measure_eq_lem_3202 (γ γ' i) : FilteredRingGrading.ConvexMeasureShiftNs (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) (B.core_arithmetic_eq_of_matrix_lem_476 γ' γ i) := by
  have c := B.convex_measure_eq_lem_100 γ γ'
  have o := fun γ => (B.convex_measure_ne_zero_lem_166 γ).matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 i) (d := e p i) (by simp)
  rw [core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_5090 ((B.convex_measure_ne_zero_lem_166 γ').f i)]
  have k := c.matrix_linear_prop_of_zmod_lem_18 (d := e p i) (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem i) (.inr ⟨1, by simp⟩)
  have k' := c.matrix_linear_prop_of_zmod_lem_30 (d := e p i) (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 i) (.inr ⟨1, by simp⟩)
  exact (convex_measure_eq_zero_lem_826 (o γ').symm (o γ) ((o γ').symm.convex_measure_iff_lem_44.1 k.symm)
    ((o γ').symm.convex_measure_iff_lem_44.1 k'.symm)).1
theorem integral_eq_lem_134 (γ γ' i) : norm_integral_eq_of_measurable_lem (B.core_arithmetic_eq_of_matrix_lem_476 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ).f i) = _ := (B.convex_measure_ne_zero_lem_166 γ).matrix_linear_eq_lem_3124 (matrix_linear_ne_zero_lem i)
  have hh : norm_integral_eq_of_measurable_lem ((B.convex_measure_ne_zero_lem_166 γ').h i) = _ := (B.convex_measure_ne_zero_lem_166 γ').convex_measure_eq_lem_7316 (convex_measure_eq_lem_5268 i)
  rw [core_arithmetic_eq_of_matrix_lem_476, convex_measure_le_lem_3988, hf, hh, convex_measure_eq_zero_lem_492 (B.convex_measure_eq_lem_100 γ γ'), ← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158, B.integral_eq_lem_212]
  ring
variable [IsAlgClosed K] (hM : M.mass_2 = 1)
private def mvpolyPolyDerivDef_50 {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N} (Φ : ConvexMeasureNs34 a → ConvexMeasureNs34 b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, ConvexMeasureNs1172 A C D → ConvexMeasureNs1172 (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (convex_measure_eq_lem_504 : ∀ {A C}, ConvexMeasureNs92 A C → convex_measure_eq_lem_828 (Φ A) (Φ C) = convex_measure_eq_lem_828 A C)
    (injDef_56 : ∀ {A}, A.ConvexMeasureNs1760 → (Φ A).ConvexMeasureNs1760) : ConvexMeasureNs1978 (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  convex_measure_ne_zero_lem_166 γ := Φ (B.convex_measure_ne_zero_lem_166 γ)
  add γ γ' h_step_hyp_36504 h := sum (B.add γ γ' h_step_hyp_36504 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  integral_eq_lem_164 γ γ' := (convex_measure_eq_lem_504 (B.convex_measure_eq_lem_100 γ γ')).trans (B.integral_eq_lem_164 γ γ')
  one := eqv B.one
  prop_fld_442 I γ h := injDef_56 (B.prop_fld_442 I γ h)
include hM in
theorem convex_measure_eq_lem_2872 (i : ConvexMeasureNs142 a b) :
    ∃ B' : ConvexMeasureNs1978 (X.convexMeasureDef_358 i), B'.m = B.m ∧ ∀ γ, B'.convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 i :=
  ⟨B.mvpolyPolyDerivDef_50 (·.convexMeasureDef_358 i) (fun h => ⟨congrArg i.convexMeasureDef_370 h.1, congrArg i.convexMeasureDef_370 h.2⟩)
    (fun h => ⟨(convex_measure_iff_lem_234 i).2 h.1, (congrArg i.convexMeasureDef_370 h.2.1).trans (convex_measure_eq_lem_1150 _ _ _ _),
      (congrArg i.convexMeasureDef_370 h.2.2).trans (convex_measure_eq_lem_1150 _ _ _ _)⟩)
    (convex_measure_eq_lem_7336 i) (fun _ => convex_measure_eq_lem_2520 i.hom (i.matrixLinearDef_900 Unit) _ _) (convex_measure_iff_lem_208 hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem polynomial_rings_eq_lem_2502 :
    ∃ B' : ConvexMeasureNs1978 X.det_sum_exists_lem, B'.m = B.m ∧ ∀ γ, B'.convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).det_sum_exists_lem :=
  ⟨B.mvpolyPolyDerivDef_50 (·.det_sum_exists_lem) (fun h => ⟨by rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_1302, h.2], by rw [convex_measure_eq_lem_6280, convex_measure_eq_lem_6280, h.1]⟩)
    (fun h => ⟨h.1.det_sum_exists_lem, by rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_1302, convex_measure_eq_lem_1302, h.2.2],
      by rw [convex_measure_eq_lem_6280, convex_measure_eq_lem_6280, convex_measure_eq_lem_6280, h.2.1]⟩)
    convex_measure_eq_lem_4168 (fun {A C} h => by
      show tensorLiouvilleDef_126 (A.det_sum_exists_lem.f 0) (C.det_sum_exists_lem.f 0) = _
      rw [convex_measure_eq_lem_1302, convex_measure_eq_lem_1302]
      exact h.lin_indep_integral_zmod_eq_zero_lem (convex_measure_eq_lem_5268 0))
    (ConvexMeasureNs1760.det_sum_exists_lem hM), rfl, fun _ => rfl⟩
include hM in
theorem abs_le_lem_580 (ι) :
    ∃ B' : ConvexMeasureNs1978 (X.tensor_liouville_le_lem_2 ι), B'.m = B.m ∧ ∀ γ, B'.convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).tensor_liouville_le_lem_2 ι :=
  ⟨B.mvpolyPolyDerivDef_50 (·.tensor_liouville_le_lem_2 ι)
    (fun h => ⟨by rw [convex_measure_eq_lem_6442, convex_measure_eq_lem_6442]; exact h.F (matrix_linear_ne_zero_lem (ι 0)),
      by rw [convex_measure_eq_lem_1110, convex_measure_eq_lem_1110]; exact h.H (convex_measure_eq_lem_5268 (ι 0))⟩)
    (fun h => ⟨h.1.tensor_liouville_le_lem_2 ι, by rw [convex_measure_eq_lem_6442, convex_measure_eq_lem_6442, convex_measure_eq_lem_6442]; exact h.F (matrix_linear_ne_zero_lem (ι 0)),
      by rw [convex_measure_eq_lem_1110, convex_measure_eq_lem_1110, convex_measure_eq_lem_1110]; exact h.H (convex_measure_eq_lem_5268 (ι 0))⟩)
    (fun c A => convex_measure_eq_lem_480 c A ι)
    (fun {A C} h => by
      show tensorLiouvilleDef_126 ((A.tensor_liouville_le_lem_2 ι).f 0) ((C.tensor_liouville_le_lem_2 ι).f 0) = _
      rw [convex_measure_eq_lem_6442, convex_measure_eq_lem_6442]
      exact h.lin_indep_integral_zmod_eq_zero_lem_2 (matrix_linear_ne_zero_lem (ι 0)))
    (ConvexMeasureNs1760.tensor_liouville_le_lem_2 hM · ι), rfl, fun _ => rfl⟩
def map (i : ConvexMeasureNs142 a b) : ConvexMeasureNs1978 (X.convexMeasureDef_358 i) := (B.convex_measure_eq_lem_2872 hM i).choose
def det_sum_exists_lem : ConvexMeasureNs1978 X.det_sum_exists_lem := (B.polynomial_rings_eq_lem_2502 hM).choose
def tensor_liouville_le_lem_2 (ι : ℕ ↪ ℕ) : ConvexMeasureNs1978 (X.tensor_liouville_le_lem_2 ι) := (B.abs_le_lem_580 hM ι).choose
@[simp] theorem convex_measure_eq_lem_5440 (i : ConvexMeasureNs142 a b) : (B.map hM i).m = B.m := (B.convex_measure_eq_lem_2872 hM i).choose_spec.1
@[simp] theorem convex_measure_eq_lem_3480 (i : ConvexMeasureNs142 a b) (γ) : (B.map hM i).convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).convexMeasureDef_358 i :=
  (B.convex_measure_eq_lem_2872 hM i).choose_spec.2 γ
@[simp] theorem convex_measure_eq_lem_4786 : (B.det_sum_exists_lem hM).m = B.m := (B.polynomial_rings_eq_lem_2502 hM).choose_spec.1
@[simp] theorem convex_measure_eq_lem_6312 (γ) : (B.det_sum_exists_lem hM).convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).det_sum_exists_lem :=
  (B.polynomial_rings_eq_lem_2502 hM).choose_spec.2 γ
@[simp] theorem convex_measure_eq_lem_540 (ι) : (B.tensor_liouville_le_lem_2 hM ι).m = B.m := (B.abs_le_lem_580 hM ι).choose_spec.1
@[simp] theorem convex_measure_eq_lem_6600 (ι γ) : (B.tensor_liouville_le_lem_2 hM ι).convex_measure_ne_zero_lem_166 γ = (B.convex_measure_ne_zero_lem_166 γ).tensor_liouville_le_lem_2 ι :=
  (B.abs_le_lem_580 hM ι).choose_spec.2 γ
end ConvexMeasureNs1978
end PlacedTensorLiouville.MatrixLinearNs370
