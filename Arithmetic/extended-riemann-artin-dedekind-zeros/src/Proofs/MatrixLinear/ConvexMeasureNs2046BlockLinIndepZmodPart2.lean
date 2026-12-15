module

public import Proofs.ConvexMeasure.MatrixLinearNs370AbsExistsPred256Part2

public import Proofs.CoreArithmetic.ConvexMeasureNs2046CoreArithmeticEqPart2

import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046

open CoreArithmeticNs3666 ConvexMeasureNs34

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {L : Type}

theorem lin_indep_zmod_eq_lem_4 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u artin_galois_eq_lem_9628 => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) artin_galois_eq_lem_9628) (congrArg (· j) artin_galois_eq_lem_9628)

theorem abs_eq_lem_450 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (i j : ℕ) : Y.IsMatrixLinearEqPred1266 i
    (X.f j) ∧ Y.IsMatrixLinearEqPred1266 i (X.h j) := by
  have hii : IsZmodEventuallyPred p i (e p i) ≠ 0 := by simp
  refine ⟨h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 i) hii (matrix_linear_ne_zero_lem j) ?_, h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 i) hii
      (convex_measure_eq_lem_5268 j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : CoreArithmeticNs1634 t) {δ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p}
    (hδ : CoreArithmeticNs238 t Finset.univ δ)

include ht hδ

theorem matrix_linear_eq_lem_2692 (X : ConvexMeasureNs34 a) (l : L) :
    ConvexMeasureNs1212 (a.comp δ) (fun d => X.F (zmodDef_72 (t l) d)) fun φ => X.H (matrixLinearDef_1534 (t l) φ) := by
  have h_step_hyp_20846 : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have matrix_linear_eq_lem_2184 : LinearIndependent (ZMod p) ![IsZmodEventuallyPred p (t l 0), IsZmodEventuallyPred p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u artin_galois_eq_lem_9628 => by
      simpa [h_step_hyp_20846, h_step_hyp_20846.symm] using
        And.intro (LinearMap.congr_fun artin_galois_eq_lem_9628 (e p (t l 0))) (LinearMap.congr_fun artin_galois_eq_lem_9628 (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_178 _ _ (convex_measure_ne_zero_lem_124 hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [ConvexMeasureNs1594.convex_measure_eq_lem_7254, X.prop_fld_2368 _ _ (hφ.matrixLinearDef_1534 _)]
    exact congrArg X.H (hδ.IsAbsZmodEqPred2 ht g l φ)
  · intro c d hc
    rw [map_smul, X.convex_measure_eq_lem_2454 _ _ hc]
  · intro c φ hc
    rw [show matrixLinearDef_1534 (t l) (c • φ) = c • matrixLinearDef_1534 (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.convex_measure_ne_zero_lem_106 c _ hc
  · simpa using X.convex_measure_eq_zero_lem_364 (matrix_linear_ne_zero_lem (t l 0))
  · simpa using X.matrix_linear_eq_zero_lem_88 (convex_measure_eq_lem_5268 (t l 0)) (by simp)
  · simpa using X.matrix_linear_eq_lem_12230.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (lin_indep_zmod_eq_lem_4 h_step_hyp_20846)
  · simpa [Ne.symm h_step_hyp_20846] using X.matrix_linear_eq_lem_12230.integral_eq_lem_466 (convex_measure_eq_lem_5268 (t l 1)) (matrix_linear_ne_zero_lem (t l 0))
  · simpa using X.matrix_linear_eq_lem_12230.matrix_linear_eq_zero_of_lin_indep_zmod_lem (convex_measure_eq_lem_5268 _) (convex_measure_eq_lem_5268 _) matrix_linear_eq_lem_2184
  · simpa using X.matrix_linear_eq_of_lin_indep_submodule_lem_18 (LinearIndependent.pair_add_left_iff.mpr (lin_indep_zmod_eq_lem_4 h_step_hyp_20846)) (span _ _)
  · rw [show matrixLinearDef_1534 (t l) (IsZmodEventuallyPred p 0 + IsZmodEventuallyPred p 1) = IsZmodEventuallyPred p (t l 0) + IsZmodEventuallyPred p (t l 1) by
      rw [← matrix_linear_eq_lem_5900, ← matrix_linear_eq_lem_5900]; exact LinearMap.add_comp _ _ _]
    simpa using X.matrix_linear_eq_of_lin_indep_submodule_lem_6 (⟨fun e0 => by simpa [h_step_hyp_20846] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((convex_measure_eq_lem_5268 (p := p) (t l 0)).2.and (convex_measure_eq_lem_5268 (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (convex_measure_eq_lem_5268 _)
            (LinearIndependent.pair_add_left_iff.mpr matrix_linear_eq_lem_2184) (span _ _)

def core_arithmetic_prop_of_matrix_lem (X : ConvexMeasureNs34 a) (l : L) : ConvexMeasureNs34 (a.comp δ) := (matrix_linear_eq_lem_2692 ht hδ X l).convexMeasureDef_638

theorem matrix_linear_eq_lem_5116 (X : ConvexMeasureNs34 a) (l : L) (i : ℕ) : (core_arithmetic_prop_of_matrix_lem ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (matrix_linear_eq_lem_4856 (t l) i)

theorem matrix_linear_eq_lem_2178 (X : ConvexMeasureNs34 a) (l : L) (i : ℕ) : (core_arithmetic_prop_of_matrix_lem ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (matrix_linear_eq_lem_5900 (t l) i)

theorem matrix_linear_eq_lem_7902 {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (l l' : L) : ConvexMeasureNs92 (core_arithmetic_prop_of_matrix_lem ht hδ X l)
    (core_arithmetic_prop_of_matrix_lem ht hδ Y l') := by
  have key : ∀ j, (core_arithmetic_prop_of_matrix_lem ht hδ Y l').IsMatrixLinearEqPred1266 0 ((core_arithmetic_prop_of_matrix_lem ht hδ X l).f j) ∧
      (core_arithmetic_prop_of_matrix_lem ht hδ Y l').IsMatrixLinearEqPred1266 0 ((core_arithmetic_prop_of_matrix_lem ht hδ X l).h j) := fun j => by
    simp only [ConvexMeasureNs34.IsMatrixLinearEqPred1266, matrix_linear_eq_lem_5116, matrix_linear_eq_lem_2178]
    exact abs_eq_lem_450 h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem matrix_linear_eq_lem_5018 [DecidableEq L] {X Y : ConvexMeasureNs34 a} (h : ConvexMeasureNs92 X Y) (l l' : L) :
    convex_measure_eq_lem_828 (core_arithmetic_prop_of_matrix_lem ht hδ X l) (core_arithmetic_prop_of_matrix_lem ht hδ Y l') = if l = l' then convex_measure_eq_lem_828 X Y else 0 := by
  simp only [ConvexMeasureNs34.convex_measure_eq_lem_828, matrix_linear_eq_lem_5116]
  split_ifs with hl
  · subst hl
    exact h.lin_indep_integral_zmod_eq_zero_lem_2 (matrix_linear_ne_zero_lem _)
  · exact h.matrix_linear_eq_zero_of_lin_indep_zmod_lem_2 (lin_indep_zmod_eq_lem_4 fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : ConvexMeasureNs884 (p := p) → X}
  (hf : ∀ γ γ', tensorLiouvilleDef_126 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem matrix_linear_eq_lem_6926 {γ γ' h_step_hyp_36504 : ConvexMeasureNs884} (h : ∀ μ, h_step_hyp_36504.1 μ = γ.1 μ + γ'.1 μ) : f h_step_hyp_36504 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : ConvexMeasureNs884 (p := p)) => ConvexMeasureNs2046.integrable_abs_integral_eq_lem supp γ.2 γ'.2
  have g : ∀ γ₀ : ConvexMeasureNs884, ∫ μ, (h_step_hyp_36504.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : ConvexMeasureNs884 (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_4748 ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (convex_measure_le_lem_3684 _ _ _) two_pos.le))
  rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]
  simp only [hf, g, c γ h_step_hyp_36504, c γ' h_step_hyp_36504, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem matrix_linear_eq_lem_13564 {c : ℝ≥0} {γ γ' : ConvexMeasureNs884} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine PlacedTensorLiouville.CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_4748 (le_of_eq ?_)
  rw [convex_measure_eq_lem_5064, hf, convex_measure_eq_lem_6884, mul_pow, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, hf, hf, e1, e2]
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

private theorem matrix_linear_eq_zero_lem_308 (hM : M.mass_2 = 1) (X₀ : ConvexMeasureNs34 a) (Y : L → ConvexMeasureNs34 a)
    (hY : ∀ i j, ConvexMeasureNs92 (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : ConvexMeasureNs34 a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr CoreArithmeticNs3666.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr CoreArithmeticNs3666.box 0) ∧
      (∀ V : ConvexMeasureNs34 a, (∀ i ∈ l, ConvexMeasureNs92 (Y i) V) → ConvexMeasureNs92 Z V ∧ convex_measure_eq_lem_828 Z V =
          (l.map fun i => convex_measure_eq_lem_828 (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → convex_measure_eq_lem_828 (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).ConvexMeasureNs1760) →
          Z.ConvexMeasureNs1760) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        ConvexMeasureNs34.tendsto_abs_lt_lem hM X₀⟩
    · have h0 := (ConvexMeasureNs34.matrix_linear_eq_lem_12230 V).smul 0 1
      rw [ConvexMeasureNs34.convex_measure_eq_lem_98] at h0
      simpa [ConvexMeasureNs34.ConvexMeasureNs92, ConvexMeasureNs34.IsMatrixLinearEqPred1266] using h0
    · simp [ConvexMeasureNs34.convex_measure_eq_lem_828]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have h_step_hyp_14122 := hC (Y i) fun j _ => hY j i
    have hs := ConvexMeasureNs34.convex_measure_eq_lem_3594 h_step_hyp_14122.1.symm
    refine ⟨(Y i).box Z h_step_hyp_14122.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun h_step_hyp_7524 h_nat_deg_hyp_74 => ?_⟩
    · have h_step_hyp_16490 := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.convex_measure_eq_lem_100 (hV i List.mem_cons_self) h_step_hyp_16490.1, ?_⟩
      rw [hs.convex_measure_eq_lem_828 (hV i List.mem_cons_self) h_step_hyp_16490.1, h_step_hyp_16490.2, List.map_cons, List.sum_cons]
    · refine ConvexMeasureNs34.ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM hs ?_ (h_nat_deg_hyp_74 i List.mem_cons_self)
        (hU (fun j hj k hk => h_step_hyp_7524 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => h_nat_deg_hyp_74 j (List.mem_cons_of_mem _ hj))
      have witt_subspace_eq_zero_lem_174 : convex_measure_eq_lem_828 Z (Y i) = 0 := by
        rw [h_step_hyp_14122.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact h_step_hyp_7524 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [ConvexMeasureNs34.convex_measure_eq_lem_828, convex_measure_eq_lem_500]
      exact witt_subspace_eq_zero_lem_174

theorem sum_eq_zero_lem_4 [Fintype L] (hM : M.mass_2 = 1) (X₀ : ConvexMeasureNs34 a) (Y : L → ConvexMeasureNs34 a)
    (hc : ∀ i j, ConvexMeasureNs92 (Y i) (Y j)) : ∃ Z : ConvexMeasureNs34 a,
        (∀ d, Z.F d = core_arithmetic_prop_lem_1546 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = core_arithmetic_prop_lem_1546 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, ConvexMeasureNs92 (Y i) V) → ConvexMeasureNs92 Z V ∧ convex_measure_eq_lem_828 Z V = ∑ i, convex_measure_eq_lem_828 (Y i) V) ∧
      ((∀ i j, i ≠ j → convex_measure_eq_lem_828 (Y i) (Y j) = 0) → (∀ i, (Y i).ConvexMeasureNs1760) → Z.ConvexMeasureNs1760) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := matrix_linear_eq_zero_lem_308 hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun h_step_hyp_7524 h_nat_deg_hyp_74 => hU (fun i _ j _ hij => h_step_hyp_7524 i j hij)
      fun i _ => h_nat_deg_hyp_74 i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046
