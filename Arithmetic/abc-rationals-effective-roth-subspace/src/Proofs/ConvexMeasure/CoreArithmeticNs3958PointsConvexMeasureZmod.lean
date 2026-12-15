import Proofs.CoreArithmetic.CoreArithmeticNs3958ComplexAnalyticStruct8
import Proofs.ConvexMeasure.ExplicitBoundsExpSumStruct2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_prop_of_zmod_lem_218 {q : ℕ} [NeZero q] {E : σ → towerBound → ZMod q}
    (h : MatrixLinearNs1134 fun ω α => E α ω) (β : σ) : MatrixLinearNs1134 (E β) :=
  h.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem sum_le_of_zmod_lem_46 (hz : ZmodZmodStruct ζ κ κ₁ l) (E E' : σ → towerBound → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : MatrixLinearNs1134 fun ω α => E α ω) (h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(MatrixLinearNs370.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ h_exp_le_hyp_114 fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have h_prod_hyp_2 : ∀ F : σ → towerBound → ZMod (p ^ n), (MatrixLinearNs1134 fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ h_exp_le_hyp_114, Finset.sum_insert hβ, h_prod_hyp_2 E hE,
      h_prod_hyp_2 E' h_exp_le_hyp_114]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (convex_measure_prop_of_zmod_lem_218 hE β) (convex_measure_prop_of_zmod_lem_218 h_exp_le_hyp_114 β)

end Points

def IsPrimeSumZmodLePred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (P : Nat.Primes) (E E' : σ → towerBound → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.IsDisjointAbsPrimeEventuallyPred → ConvexMeasureNs634 ((P : ℕ) ^ n) Z E p → ConvexMeasureNs634 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.IsAbsExistsPred204 P E a) (S.IsAbsExistsPred204 P E' a) ≤ (∑ x, (a x : ℝ)) * S.primeDef_160 (p + p')

theorem convex_measure_le_lem_2702 : IsPrimeSumZmodLePred := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_exp_le_hyp_114 hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans h_exp_le_hyp_114.2)
  have diff_on_diff_exists_lem_8 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.val_fld_5290 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.log_le_fld_32 P hP).2 n.cast_nonneg
  have hH (α : σ) : MatrixLinearNs370.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.val_fld_5290) :=
    (convex_measure_eq_lem_6292 _ Z E E' p p' hE h_exp_le_hyp_114 hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hp))
  have h := sum_le_of_zmod_lem_46 (S.prop_fld_56 P hP) E E' a hE.1 h_exp_le_hyp_114.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [CoreArithmeticNs1672.primeDef_160, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def IsPrimeZmodMemPred : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.IsDisjointAbsPrimeEventuallyPred → MatrixLinearNs1134 (fun ω α => E α ω) →
    dist (S.IsAbsExistsPred204 P E a) (S.IsAbsExistsPred204 P E b) = coreArithmeticDef_1642 S a b ∧ norm_integral_eq_of_measurable_lem (S.IsAbsExistsPred204 P E a) = coreArithmeticDef_1642 S a 0 ∧
      tensorLiouvilleDef_126 (S.IsAbsExistsPred204 P E a) (S.IsAbsExistsPred204 P E b) = sumDef_54 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section CoreArithmeticNs920

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_eq_lem_348 (S : CoreArithmeticNs1672 d n) (u v : σ × Fin n → ℝ) :
    sumDef_54 S (fun x => u x - v x) (fun x => u x - v x) =
      sumDef_54 S u u - sumDef_54 S u v - sumDef_54 S v u + sumDef_54 S v v := by
  simp only [sumDef_54, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem abs_sum_le_lem_32 (S : CoreArithmeticNs1672 d n) (c : σ × Fin n → ℝ) :
    sumDef_54 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.prop_fld_2326
  simp only [sumDef_54, matrixMatrixDef_4, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end CoreArithmeticNs920

theorem convex_measure_eq_lem_3894 : IsPrimeZmodMemPred := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (S.IsAbsExistsPred204 P E u) (S.IsAbsExistsPred204 P E v) =
      sumDef_54 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.prop_fld_56 P hP).gram E u v hU
  have h_step_hyp_16176 (u : σ × Fin n → ℝ≥0) : norm_integral_eq_of_measurable_lem (S.IsAbsExistsPred204 P E u) ^ 2 =
      sumDef_54 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, CoreArithmeticNs3666.tensorLiouvilleDef_126, dist_self]
    ring
  have hdist : dist (S.IsAbsExistsPred204 P E a) (S.IsAbsExistsPred204 P E b) ^ 2 =
      sumDef_54 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [convex_measure_eq_lem_348, ← hip, ← hip, ← hip, ← hip, CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126, CoreArithmeticNs3666.tensorLiouvilleDef_126,
      dist_self, dist_self, dist_comm (S.IsAbsExistsPred204 P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [coreArithmeticDef_1642, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [coreArithmeticDef_1642, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← h_step_hyp_16176]
    exact (Real.sqrt_sq dist_nonneg).symm

def IsAbsSumLePred20 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    coreArithmeticDef_1642 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem convex_measure_eq_lem_4462 : IsAbsSumLePred20 := by
  intro A d n S σ _ _ a b
  have := S.prop_fld_2326
  rw [coreArithmeticDef_1642, Real.sq_sqrt']
  exact max_le (abs_sum_le_lem_32 S _) (by positivity)

def IsConvexMeasureEqPred26 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), IsCoreArithmeticMemPred36 S (fun P E => S.IsAbsExistsPred204 P E a) ∧
      IsCoreArithmeticMemPred36 S fun P E => S.prime_eq_fld P E a

theorem convex_measure_eq_lem_6620 : IsConvexMeasureEqPred26 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.prop_fld_56 P hP).zmod_eq_lem_226 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.zmod_eq_lem_226 E a g hU

end ExplicitBounds.CoreArithmeticNs3958
