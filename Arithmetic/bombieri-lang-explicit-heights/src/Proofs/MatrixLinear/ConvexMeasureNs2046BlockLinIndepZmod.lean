module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred256
public import Proofs.CoreArithmetic.ConvexMeasureNs2046CoreArithmeticEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
open CoreArithmeticNs3666 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {L : Type}

theorem lin_indep_zmod_eq_lem_4 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (IsZmodEventuallyPred p i) hst, by simpa [h.symm] using congrArg (IsZmodEventuallyPred p j) hst⟩

theorem abs_eq_lem_450 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i (X.f j) ∧ Y.IsMatrixLinearEqPred1266 i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) (by simp) (matrix_linear_ne_zero_lem j) (.inl (by simp [ne])),
      h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) (by simp) (convex_measure_eq_lem_5268 j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) {δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p} (hδ : CoreArithmeticNs238 t Finset.univ δ)
include ht hδ
theorem matrix_linear_eq_lem_2692 (X : ConvexMeasureNs34 a) (l : L) :
    ConvexMeasureNs1212 (a.comp δ) (fun d => X.F (zmodDef_72 (t l) d)) fun φ => X.H (matrixLinearDef_1534 (t l) φ) :=
  { convex_measure_eq_lem_5832 X (t l) with
    prop_fld_178 g d hd := by rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ (convex_measure_ne_zero_lem_124 hd), (hδ g).1 l (Finset.mem_univ l)]
    prop_fld_2368 g φ hφ := (X.prop_fld_2368 _ _ (hφ.matrixLinearDef_1534 _)).trans (congrArg X.H (hδ.IsAbsZmodEqPred2 ht g l φ)) }
def core_arithmetic_prop_of_matrix_lem (X : ConvexMeasureNs34 a) (l : L) : ConvexMeasureNs34 (a.comp δ) := (matrix_linear_eq_lem_2692 ht hδ X l).convexMeasureDef_638
theorem matrix_linear_eq_lem_5116 (X : ConvexMeasureNs34 a) (l : L) (i : ℕ) : (core_arithmetic_prop_of_matrix_lem ht hδ X l).f i = X.f (t l i) := convex_measure_eq_lem_6442 X (t l) i
theorem matrix_linear_eq_lem_2178 (X : ConvexMeasureNs34 a) (l : L) (i : ℕ) : (core_arithmetic_prop_of_matrix_lem ht hδ X l).h i = X.h (t l i) := convex_measure_eq_lem_1110 X (t l) i
theorem matrix_linear_eq_lem_7902 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (l l' : L) : ConvexMeasureNs92 (core_arithmetic_prop_of_matrix_lem ht hδ X l) (core_arithmetic_prop_of_matrix_lem ht hδ Y l') := by
  simp only [ConvexMeasureNs92, IsMatrixLinearEqPred1266, matrix_linear_eq_lem_5116, matrix_linear_eq_lem_2178]
  exact ⟨(abs_eq_lem_450 h _ _).1, (abs_eq_lem_450 h _ _).2, (abs_eq_lem_450 h _ _).1, (abs_eq_lem_450 h _ _).2⟩
theorem matrix_linear_eq_lem_5018 [DecidableEq L] {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (l l' : L) :
    convex_measure_eq_lem_828 (core_arithmetic_prop_of_matrix_lem ht hδ X l) (core_arithmetic_prop_of_matrix_lem ht hδ Y l') = if l = l' then convex_measure_eq_lem_828 X Y else 0 := by
  rw [convex_measure_eq_lem_828, matrix_linear_eq_lem_5116, matrix_linear_eq_lem_5116]
  split_ifs with e
  · exact e ▸ h.lin_indep_integral_zmod_eq_zero_lem_2 (matrix_linear_ne_zero_lem _)
  · exact h.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (lin_indep_zmod_eq_lem_4 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : ConvexMeasureNs884 (p := p) → X}
  (hf : ∀ γ γ', tensorLiouvilleDef_126 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem matrix_linear_eq_lem_6926 {γ γ' h_step_hyp_36504 : ConvexMeasureNs884} (h : ∀ μ, h_step_hyp_36504.1 μ = γ.1 μ + γ'.1 μ) : f h_step_hyp_36504 = f γ ⊞₂ f γ' := by
  have add : ∀ η, tensorLiouvilleDef_126 (f η) (f h_step_hyp_36504) = tensorLiouvilleDef_126 (f η) (f γ) + tensorLiouvilleDef_126 (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrable_abs_integral_eq_lem supp η.2 γ.2) (integrable_abs_integral_eq_lem supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : norm_integral_eq_of_measurable_lem (f γ ⊞₂ f γ') ^ 2 = norm_integral_eq_of_measurable_lem (f h_step_hyp_36504) ^ 2 := by
    rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, add, convex_measure_eq_lem_500 (f h_step_hyp_36504), convex_measure_eq_lem_500 (f h_step_hyp_36504), add, add,
      convex_measure_eq_lem_500 (f γ') (f γ)]
    ring
  exact convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 sq.ge) (by rw [sq, ← convex_measure_eq_zero_lem_266, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem matrix_linear_eq_lem_13564 {c : ℝ≥0} {γ γ' : ConvexMeasureNs884} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, tensorLiouvilleDef_126 (f η) (f γ') = c * tensorLiouvilleDef_126 (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_le_lem_1476, convex_measure_eq_lem_5064, mul, convex_measure_eq_lem_500 (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def integralDef_46 (P : ConvexMeasureNs884 (p := p) → ConvexMeasureNs34 a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', ConvexMeasureNs92 (P γ) (P γ'))
    (hip : ∀ γ γ', convex_measure_eq_lem_828 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (injDef_56 : ∀ (I : Set ℝ) (γ : ConvexMeasureNs884), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).ConvexMeasureNs1760) :
    ConvexMeasureNs1978 (P (.const 1)) :=
  have h_eq_hyp_7928 := fun γ γ' => ((hc γ γ').lin_indep_integral_zmod_eq_zero_lem (convex_measure_eq_lem_5268 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, convex_measure_ne_zero_lem_166 := P, integral_eq_lem_164 := hip, one := ⟨rfl, rfl⟩, prop_fld_442 := injDef_56
    add γ γ' _ h := ⟨hc γ γ', matrix_linear_eq_lem_6926 supp hip h, matrix_linear_eq_lem_6926 supp h_eq_hyp_7928 h⟩
    smul _ _ _ h := ⟨matrix_linear_eq_lem_13564 hip h, matrix_linear_eq_lem_13564 h_eq_hyp_7928 h⟩ }

variable [IsAlgClosed K]
private theorem matrix_linear_eq_zero_lem_308 (hM : M.mass_2 = 1) (X₀ : ConvexMeasureNs34 a) (Y : L → ConvexMeasureNs34 a) (hc : ∀ i j, ConvexMeasureNs92 (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : ConvexMeasureNs34 a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, ConvexMeasureNs92 (Y i) V) → ConvexMeasureNs92 Z V ∧ convex_measure_eq_lem_828 Z V = (s.map fun i => convex_measure_eq_lem_828 (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → convex_measure_eq_lem_828 (Y i) (Y j) = 0) → (∀ i, (Y i).ConvexMeasureNs1760) → Z.ConvexMeasureNs1760) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [convex_measure_eq_lem_828, ConvexMeasureNs34.f]⟩, fun _ _ => tendsto_abs_lt_lem hM X₀⟩
    have : V.IsMatrixLinearEqPred1266 0 0 := (V.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 0).2 (by simp)
    simp only [ConvexMeasureNs92, convex_measure_eq_lem_4114, convex_measure_eq_lem_880, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨matrixLinearDef_836, h_step_hyp_35656⟩ := hV (Y i) fun j => hc j i
    have sum := convex_measure_eq_lem_3594 matrixLinearDef_836.symm
    refine ⟨(Y i).box Z matrixLinearDef_836.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.convex_measure_eq_lem_100 (h i) (hV V h).1, ?_⟩, fun matrix_linear_eq_zero_lem_1342 injDef_56 => ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM sum ?_ (injDef_56 i) (hU matrix_linear_eq_zero_lem_1342 injDef_56)⟩
    · rw [sum.convex_measure_eq_lem_828 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [convex_measure_eq_lem_828, convex_measure_eq_lem_500]
      refine h_step_hyp_35656.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact matrix_linear_eq_zero_lem_1342 j i fun e => hi (e ▸ hj)

theorem sum_eq_zero_lem_4 [Fintype L] (hM : M.mass_2 = 1) (X₀ : ConvexMeasureNs34 a) (Y : L → ConvexMeasureNs34 a)
    (hc : ∀ i j, ConvexMeasureNs92 (Y i) (Y j)) : ∃ Z : ConvexMeasureNs34 a, (∀ d, Z.F d = core_arithmetic_prop_lem_1546 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = core_arithmetic_prop_lem_1546 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, ConvexMeasureNs92 (Y i) V) → ConvexMeasureNs92 Z V ∧ convex_measure_eq_lem_828 Z V = ∑ i, convex_measure_eq_lem_828 (Y i) V) ∧
      ((∀ i j, i ≠ j → convex_measure_eq_lem_828 (Y i) (Y j) = 0) → (∀ i, (Y i).ConvexMeasureNs1760) → Z.ConvexMeasureNs1760) := by
  simpa only [Finset.sum_map_toList, core_arithmetic_prop_lem_1546] using matrix_linear_eq_zero_lem_308 hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
