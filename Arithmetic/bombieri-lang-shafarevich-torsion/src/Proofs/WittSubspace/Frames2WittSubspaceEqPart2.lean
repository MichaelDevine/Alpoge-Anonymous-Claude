import Proofs.CoreArithmetic.Frames2CoreArithmeticNs260
import Proofs.WittSubspace.Frames2WittTeichmullerMatrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs866

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_eq_lem_3374 {L : Type*} [CoreArithmeticExtendNs4 L] (e : PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLatticeNs L) (x y : FilteredRingGrading L) :
    dist (e • x) (e • y) = dist x y :=
  FilteredRingGrading.convex_measure_eq_lem_2630 _ _ _ (PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureLatticeNs.convex_measure_le_lem_1476 e x y)

def matrixSumZmodDef_8 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem sum_zmod_eq_lem_28 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((matrixSumZmodDef_8 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [matrixSumZmodDef_8, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem witt_subspace_eq_of_zmod_lem_16 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → towerBound → ZMod q} (hY : MatrixLinearNs1134 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    MatrixLinearNs1134 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_eq_lem_1092 {q : ℕ} [NeZero q] {E : towerBound → ZMod q} (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 f hf)

theorem zmod_eq_of_matrix_coeff_lem {C : Type} (w : Matrix Unit C (WittSubspaceNs46 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem witt_subspace_eq_of_zmod_lem_4 {W : MatrixLinearNs370.primeZmodDef_40 p} [NeZero p] {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (rule : MatrixSumZmodStruct8 ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → towerBound → ZMod (p ^ n)} (hY : MatrixLinearNs1134 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((matrixSumZmodDef_8 b l d).map (Int.cast : ℤ → WittSubspaceNs46 p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := zmod_eq_lem_1092 (witt_subspace_eq_of_zmod_lem_16 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((matrixSumZmodDef_8 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => sum_zmod_eq_lem_28 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (matrixSumZmodDef_8 b l d) (1 : Matrix Unit Unit (WittSubspaceNs46 p)) a hY
    (by simpa only [sum_zmod_eq_lem_28] using hU)
    (zmod_eq_of_matrix_coeff_lem _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem witt_subspace_le_of_zmod_lem {q : ℕ} {U X X' : towerBound → ZMod q} (hX : MatrixLinearNs370.Loc X) (hX' : MatrixLinearNs370.Loc X') (d : ℤ) :
    MatrixLinearNs370.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ MatrixLinearNs370.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact MatrixLinearNs370.log_card_sum_le_lem_82 ((hX.mvpoly_poly_eq_lem_28 hX').convex_measure_eq_lem_7476 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem witt_subspace_prop_of_zmod_lem_2 {W : MatrixLinearNs370.primeZmodDef_40 p} [NeZero p] {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : MatrixSumZmodStruct8 ζ ξ κ) (hz : ZmodZmodStruct ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → towerBound → ZMod (p ^ n)} {V : B → towerBound → ZMod (p ^ n)}
    (hY : MatrixLinearNs1134 fun ω α => Sum.elim Z V α ω) (hY' : MatrixLinearNs1134 fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((matrixSumZmodDef_8 b k d).map (Int.cast : ℤ → WittSubspaceNs46 p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((matrixSumZmodDef_8 b k d).map (Int.cast : ℤ → WittSubspaceNs46 p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(MatrixLinearNs370.H fun ω => Z k ω - Z' k ω) := by
  rw [witt_subspace_eq_of_zmod_lem_4 rule hY, witt_subspace_eq_of_zmod_lem_4 rule hY']
  refine (hz.mod _ _ _ (witt_subspace_eq_of_zmod_lem_16 hY b k d) (witt_subspace_eq_of_zmod_lem_16 hY' b k d)).trans ?_
  have IsConvexMeasureExistsPred82 : MatrixLinearNs370.Loc fun ω => Z k ω := hY.1.convex_measure_eq_lem_7476 fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : MatrixLinearNs370.Loc fun ω => Z' k ω := hY'.1.convex_measure_eq_lem_7476 fun ω ω' e => congrFun e (Sum.inl k)
  have hH := witt_subspace_le_of_zmod_lem (U := V b) IsConvexMeasureExistsPred82 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem witt_subspace_eq_lem_1074 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    matrixDef_822 b k c (0 : MatrixLinearNs370.AlgClosureLoc6 p) = (matrixSumZmodDef_8 b k 0).map (Int.cast : ℤ → WittSubspaceNs46 p) := by
  ext u x
  rcases x with x | x <;> simp [matrixDef_822, matrixSumZmodDef_8, Pi.single_apply]

theorem witt_teichmuller_matrix_eq_lem_8 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef_2 (Sum.inr b) t (matrixDef_822 b k c (t : MatrixLinearNs370.AlgClosureLoc6 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p) * (matrixSumZmodDef_8 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittSubspaceNs46 p) u x := by
  ext u x
  rcases x with x | x <;> simp [matrixDef_822, matrixSumZmodDef_8, wittTeichmullerMatrixDef_2, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end WittSubspaceNs866

open WittSubspaceNs866 WittSubspaceNs204 in
theorem witt_subspace_eq_zero_lem_42 : WittSubspaceNs866 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' h_step_hyp_50694 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [witt_subspace_eq_lem_1074]
    exact witt_subspace_prop_of_zmod_lem_2 rule hz hY hY' b k 0 j
  set core_arithmetic_eq_lem_19620 : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := Units.mk0 t ht
  set r := (matrixSumZmodDef_8 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → WittSubspaceNs46 p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := h_step_hyp_50694 b
  have h_not_hyp_146 : IsFrame (matrixDef_822 b k c t) := zmod_eq_of_matrix_coeff_lem _ (Sum.inr b) (by simp [matrixDef_822])
  have artin_galois_le_lem_3434 : IsFrame r := zmod_eq_of_matrix_coeff_lem _ (Sum.inr b) (by simp [r, matrixSumZmodDef_8])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => core_arithmetic_eq_lem_19620.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → towerBound → ZMod (p ^ n)}, (MatrixLinearNs1134 fun ω α => Y α ω) →
      ξ Y (wittTeichmullerMatrixDef_2 (Sum.inr b) core_arithmetic_eq_lem_19620 (matrixDef_822 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (core_arithmetic_eq_lem_19620 : MatrixLinearNs370.AlgClosureLoc6 p) from rfl, witt_teichmuller_matrix_eq_lem_8]
    exact rule.unit _ _ _ _ hY artin_galois_le_lem_3434 hu
  set T := fun D => PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D core_arithmetic_eq_lem_19620))
  have artin_galois_le_lem_2912 : ∀ {Y : A ⊕ B → towerBound → ZMod (p ^ n)}, (MatrixLinearNs1134 fun ω α => Y α ω) →
      IsZmodPropPred24 ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, MatrixLinearExpansionNs (T D • ξ Y (matrixDef_822 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (matrixDef_822 b k c t) a core_arithmetic_eq_lem_19620 h_not_hyp_146
  obtain ⟨c₁, h₁⟩ := artin_galois_le_lem_2912 hY hN
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_2912 hY' hN'
  have h_step_hyp_38800 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → MatrixLinearExpansionNs y y' e → dist y y' ≤ e :=
    fun y y' e he h => (h_ne_zero_hyp_354 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h_le_hyp_11480, h_le_hyp_440, h_le_hyp_740, h_step_hyp_13614⟩ := (h₁.and (h₂.and ((prime_le_lem_94 (p := p) c₁ (half_pos hε)).and
    (prime_le_lem_94 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := h_step_hyp_38800 _ _ _ (half_pos hε).le (h_le_hyp_11480.mono h_le_hyp_740)
  have d₂ := h_step_hyp_38800 _ _ _ (half_pos hε).le (h_le_hyp_440.mono h_step_hyp_13614)
  have bound := witt_subspace_prop_of_zmod_lem_2 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← witt_subspace_eq_lem_3374 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (matrixDef_822 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (matrixDef_822 b k c t) a)]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.Frames2
