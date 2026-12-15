module
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEq
import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : CombinatoricsGraphNs812 p γ) {N N' : CoreArithmeticNs3798 p m}

private theorem core_arithmetic_prop_lem_454 (g : MatrixLinearNs806 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k.1) ω) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) :=
  (convex_measure_iff_lem_102.1 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (matrix_linear_eq_of_zmod_lem_106 (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace WittSubspaceNs1120
include hγ

private theorem core_arithmetic_eq_lem_11338 {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.deriv_norm_eq_zero_of_supp_lem γ ι g j = (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) ⊞₂
      S.G γ (m + 1) (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) ∧
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) := by
  obtain ⟨ℒ, flat, sub, coreArithmeticDef_824, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun k : Fin d => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) (matrix_linear_eq_of_zmod_lem_106 g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (coreArithmeticDef_824 _ (flat.core_arithmetic_mem_lem_430 fun k _ => mem k)).1⟩
  rw [convex_measure_eq_lem_5090, ← convex_measure_eq_lem_5106 flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), deriv_norm_eq_zero_of_supp_lem]

private theorem core_arithmetic_eq_lem_12056 {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    absDef_484 (zmodDef_204 ι (prod_eq_lem_8 g j)) (S.deriv_norm_eq_zero_of_supp_lem γ ι g (Function.update j l (j l + 1))) = S.deriv_norm_eq_zero_of_supp_lem γ ι g j := by
  have deriv_norm_eventually_lem : ∀ k : Fin d, MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) := fun k => matrix_linear_eq_lem_4522 (zmod_iff_lem_54 g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, coreArithmeticDef_824⟩ := S.core_arithmetic_eq_lem_11338 (ι := ι) (g := g) hγ hj l
  let Z₁ : towerBound → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => zmodZmodDef p (j k.1) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k.1) ω)
  obtain ⟨fn, polynomial_rings_prop_lem_1734⟩ := matrix_linear_eq_lem_5580 (ι := ι) (g := g) hj
  have toPair : IsConvexMeasureEqPred184 (zmodDef_204 ι (prod_eq_lem_8 g j)) (mvpoly_poly_eq_lem_28 Z₁ (zmodZmodDef p (j l) ∘ polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have wittDef_16 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z₁ (zmodZmodDef p (j l) ∘ polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l))) (zmodDef_204 ι (prod_eq_lem_8 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (polynomial_rings_prop_lem_1734 ω ω' e) k.1) (congrFun (polynomial_rings_prop_lem_1734 ω ω' e) l)
  have ind : Indep Z₁ (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) :=
    (core_arithmetic_prop_lem_454 g l).mono (fun _ _ e => funext fun k => congrArg (zmodZmodDef p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : ConvexMeasureConeNs2 Z₁ (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) :=
    (closed_abs_eq_lem_2 Z₁).1.core_arithmetic_prop_lem_1546 fun k hk => (S.zmod_le_lem_40 hγ (hj k) (deriv_norm_eventually_lem k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.core_arithmetic_eq_lem_11338 hγ hj' l).1, Function.update_self,
    convex_measure_eq_lem_5068 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], convex_measure_eq_lem_4194 toPair wittDef_16,
    convex_measure_eq_lem_5218 (Z := zmodZmodDef p (j l) ∘ polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) ind (fun _ _ e => congrArg (zmodZmodDef p (j l)) e) coreArithmeticDef_824 fix
      ((S.convex_measure_le_lem_3974 hγ hl').eqv.polynomial_rings_exists_lem (deriv_norm_eventually_lem l)),
    S.core_arithmetic_eq_of_zmod_lem_106 hγ hl' (deriv_norm_eventually_lem l), split]

private theorem core_arithmetic_le_lem_3208 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : ConvexMeasureConeNs2 (zmodDef_204 ι N) u) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N') u ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) u := by
  refine matrix_linear_prop_lem_1552 h le (P := fun B => tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι B) u ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.matrix_linear_exists_lem_846 hγ hj, S.matrix_linear_exists_lem_846 hγ hj', ← S.core_arithmetic_eq_lem_12056 hγ hj hl]
  exact (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 _).2.2.1 u (hu.mono (matrix_linear_le_lem_756 hN))

private theorem core_arithmetic_eq_lem_20498 (h : N'.FG) (le : N ≤ N') :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.matrix_linear_eq_lem_4984 (ι := ι) hγ (matrix_linear_eq_lem_13260 h le)
  refine le_antisymm ?_ (S.matrix_linear_le_lem_904 hγ h le)
  rw [convex_measure_eq_lem_500, ← norm, ← convex_measure_eq_zero_lem_266]
  exact S.core_arithmetic_le_lem_3208 hγ h le fix

theorem core_arithmetic_eq_lem_15784 (h : N'.FG) (le : N ≤ N') : absDef_484 (zmodDef_204 ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = S.IsMatrixLinearExistsPred640 γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.matrix_linear_eq_lem_4984 (ι := ι) hγ (matrix_linear_eq_lem_13260 h le)
  obtain ⟨mem, self, -, -, sum_ne_zero_of_abs_lem⟩ := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (zmodDef_204 ι N)).1 (closed_abs_eq_lem_2 _).2 (S.IsMatrixLinearExistsPred640 γ ι N')
  have close := sum_ne_zero_of_abs_lem _ fix
  have up := S.core_arithmetic_le_lem_3208 hγ h le mem
  have dist_eq := abs_le_lem_16 (S.IsMatrixLinearExistsPred640 γ ι N) (absDef_484 (zmodDef_204 ι N) (S.IsMatrixLinearExistsPred640 γ ι N'))
  rw [convex_measure_eq_lem_500, S.core_arithmetic_eq_lem_20498 hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [absDef_484] at dist_eq ⊢
  linarith

private theorem core_arithmetic_le_lem_1078 (h : N.FG) (h' : N'.FG) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') ≤ primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ := by
  have pr : absDef_484 (zmodDef_204 ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N') := by
    rw [polynomialRingsDef_124 (matrix_linear_eq_lem_10320 h h') (matrix_linear_le_lem_756 inf_le_left) (S.matrix_linear_eq_lem_4984 hγ h').2.1, S.core_arithmetic_eq_lem_15784 hγ h' inf_le_right]
  rw [← S.core_arithmetic_eq_lem_20498 (ι := ι) hγ h inf_le_left, ← pr, convex_measure_eq_lem_500]
  exact (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 _).1 (closed_abs_eq_lem_2 _).2 _).2.2.1 _ (S.matrix_linear_eq_lem_4984 hγ h).2.1

private theorem core_arithmetic_eq_lem_4490 (h : N.FG) (h' : N'.FG) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ ∧
    S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N' = S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (primeIntegralPrimeDef p γ γ * ·) (matrix_linear_eq_lem_1994 h h')
  have left := convex_measure_le_lem_3988 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N')
  have right := convex_measure_le_lem_3988 (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N')) (S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N'))
  rw [(S.matrix_linear_eq_lem_4984 hγ h).2.2, (S.matrix_linear_eq_lem_4984 hγ h').2.2] at left
  rw [(S.matrix_linear_eq_lem_4984 hγ hs).2.2, (S.matrix_linear_eq_lem_4984 hγ (matrix_linear_eq_lem_13260 h inf_le_left)).2.2, convex_measure_eq_lem_500,
    S.core_arithmetic_eq_lem_20498 hγ hs inf_le_sup] at right
  have prod := convex_measure_le_lem_3684 (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N')) (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N')
  have h_eq_hyp_3626 := convex_measure_le_lem_3684 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N')) (S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N'))
  have h_eq_hyp_6664 := convex_measure_le_lem_3684 (S.IsMatrixLinearExistsPred640 γ ι N') (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N')) (S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N'))
  rw [S.core_arithmetic_eq_lem_20498 hγ hs le_sup_left, convex_measure_eq_lem_500, S.core_arithmetic_eq_lem_20498 hγ h inf_le_left, convex_measure_eq_lem_500] at h_eq_hyp_3626
  rw [S.core_arithmetic_eq_lem_20498 hγ hs le_sup_right, convex_measure_eq_lem_500, S.core_arithmetic_eq_lem_20498 hγ h' inf_le_right, convex_measure_eq_lem_500] at h_eq_hyp_6664
  have le := S.core_arithmetic_le_lem_1078 (ι := ι) hγ h h'
  have dist_eq := abs_le_lem_16 (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N')) (S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N')
  have nonneg := sq_nonneg (dist (S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N')) (S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem core_arithmetic_eq_lem_6912 (h : N.FG) (h' : N'.FG) : tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ :=
  (S.core_arithmetic_eq_lem_4490 hγ h h').1
theorem core_arithmetic_eq_lem_21074 (h : N.FG) (h' : N'.FG) :
    S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N' = S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N') :=
  (S.core_arithmetic_eq_lem_4490 hγ h h').2

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
