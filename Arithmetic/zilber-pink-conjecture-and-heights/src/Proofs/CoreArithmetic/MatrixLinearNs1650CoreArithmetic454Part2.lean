module
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] (S : WittSubspaceNs1120 D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : CombinatoricsGraphNs812 p γ) {N N' : CoreArithmeticNs3798 p m}

private theorem core_arithmetic_prop_lem_454 (g : MatrixLinearNs806 p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k.1) ω)
      (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) :=
  MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) ((matrix_linear_eq_of_zmod_lem_106 (ι := ι) g d).comp
    (convex_measure_eq_lem_4216 (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem matrix_linear_le_lem_1720 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace WittSubspaceNs1120
include hγ

private theorem core_arithmetic_eq_lem_11338 {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.deriv_norm_eq_zero_of_supp_lem γ ι g j = (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) ⊞₂
      S.G γ (m + 1) (j l) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) ∧
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (n := m + 1)
    (E := fun k : Fin d => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) (matrix_linear_eq_of_zmod_lem_106 (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.core_arithmetic_mem_lem_430 fun k _ => hm k)).1⟩
  conv_lhs => rw [deriv_norm_eq_zero_of_supp_lem, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [convex_measure_eq_lem_5106 flat (Finset.notMem_erase l _) fun k _ => hm k, convex_measure_eq_lem_5090]

private theorem core_arithmetic_eq_lem_12056 {g : MatrixLinearNs806 p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    absDef_484 (zmodDef_204 ι (prod_eq_lem_8 g j)) (S.deriv_norm_eq_zero_of_supp_lem γ ι g (Function.update j l (j l + 1))) = S.deriv_norm_eq_zero_of_supp_lem γ ι g j := by
  have deriv_norm_eventually_lem : ∀ k, MatrixLinearNs1134 (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k)) := fun k => matrix_linear_eq_lem_4522 (ι := ι) (zmod_iff_lem_54 g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => zmodZmodDef p (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k.1) ω)
  let Z := zmodZmodDef p (j l) ∘ polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)
  have ind : Indep Z₁ (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l)) :=
    (core_arithmetic_prop_lem_454 (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : ConvexMeasureConeNs2 Z₁ (core_arithmetic_prop_lem_1546 (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k))) :=
    (closed_abs_eq_lem_2 Z₁).1.core_arithmetic_prop_lem_1546 fun k hk =>
      (S.zmod_le_lem_40 hγ (hj k) (deriv_norm_eventually_lem k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := convex_measure_eq_lem_5218 ind (Z := Z) (fun _ _ e => congrArg (zmodZmodDef p (j l)) e)
    (S.core_arithmetic_eq_lem_11338 hγ hj l).2 fix ((S.zmod_le_lem_40 (j := j l + 1) hγ (by omega) (deriv_norm_eventually_lem l)).mono
      fun _ _ e => congrArg (zmodZmodDef p (j l + 1)) e)
  obtain ⟨v, v'⟩ := matrix_linear_eq_lem_5580 (ι := ι) (g := g) hj
  have toT : IsConvexMeasureEqPred184 (fun ω k => zmodZmodDef p (j k) (polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g k) ω)) (mvpoly_poly_eq_lem_28 Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [convex_measure_eq_lem_4194 (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.core_arithmetic_eq_lem_11338 hγ (matrix_linear_le_lem_1720 hj hl) l).1, (S.core_arithmetic_eq_lem_11338 hγ hj l).1, Function.update_self,
    convex_measure_eq_lem_5068 fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.core_arithmetic_eq_of_zmod_lem_106 hγ (by omega) (deriv_norm_eventually_lem l)]

private theorem core_arithmetic_le_lem_3208 (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : ConvexMeasureConeNs2 (zmodDef_204 ι N) u) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N') u ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) u := by
  refine matrix_linear_prop_lem_1552 h le (P := fun M => tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι M) u ≤ tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (zmodDef_204 ι (prod_eq_lem_8 g j))).1 (closed_abs_eq_lem_2 _).2
    (S.deriv_norm_eq_zero_of_supp_lem γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (matrix_linear_le_lem_756 (ι := ι) hN))
  rw [S.matrix_linear_exists_lem_846 hγ (matrix_linear_le_lem_1720 hj hl)]
  rw [S.matrix_linear_exists_lem_846 hγ hj] at ih
  exact (up.trans_eq (congrArg (tensorLiouvilleDef_126 · u) (S.core_arithmetic_eq_lem_12056 hγ hj hl))).trans ih

private theorem core_arithmetic_eq_lem_20498 (h : N'.FG) (le : N ≤ N') :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.matrix_linear_eq_lem_4984 (ι := ι) hγ (matrix_linear_eq_lem_13260 h le)
  refine le_antisymm ?_ (S.matrix_linear_le_lem_904 hγ h le)
  rw [convex_measure_eq_lem_500, ← hn, ← convex_measure_eq_zero_lem_266]
  exact S.core_arithmetic_le_lem_3208 hγ h le fix

theorem core_arithmetic_eq_lem_15784 (h : N'.FG) (le : N ≤ N') : absDef_484 (zmodDef_204 ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = S.IsMatrixLinearExistsPred640 γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.matrix_linear_eq_lem_4984 (ι := ι) hγ (matrix_linear_eq_lem_13260 h le)
  obtain ⟨mem, self, -, -, sum_ne_zero_of_abs_lem⟩ :=
    convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (zmodDef_204 ι N)).1 (closed_abs_eq_lem_2 _).2 (S.IsMatrixLinearExistsPred640 γ ι N')
  rw [absDef_484]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := sum_ne_zero_of_abs_lem _ fix
  rw [abs_le_lem_16] at a ⊢
  linarith [S.core_arithmetic_le_lem_3208 hγ h le mem, self, hn, S.core_arithmetic_eq_lem_20498 (ι := ι) hγ h le,
    convex_measure_eq_lem_500 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N')]

private theorem core_arithmetic_le_lem_1078 (h : N.FG) (h' : N'.FG) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') ≤ primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ := by
  have up := (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (zmodDef_204 ι N)).1 (closed_abs_eq_lem_2 _).2 (S.IsMatrixLinearExistsPred640 γ ι N')).2.2.1 _
    (S.matrix_linear_eq_lem_4984 (ι := ι) hγ h).2.1
  rw [← absDef_484, polynomialRingsDef_124 (matrix_linear_eq_lem_10320 (ι := ι) h h') (matrix_linear_le_lem_756 (ι := ι) inf_le_left)
    (S.matrix_linear_eq_lem_4984 (ι := ι) hγ h').2.1, S.core_arithmetic_eq_lem_15784 hγ h' inf_le_right,
    S.core_arithmetic_eq_lem_20498 hγ h inf_le_left] at up
  rwa [convex_measure_eq_lem_500]

private theorem core_arithmetic_eq_lem_4490 (h : N.FG) (h' : N'.FG) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ ∧
    S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N' = S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : primeIntegralPrimeDef p γ γ * logDef_34 (N ⊔ N') ⊥ + primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ =
      primeIntegralPrimeDef p γ γ * logDef_34 N ⊥ + primeIntegralPrimeDef p γ γ * logDef_34 N' ⊥ := by
    rw [← mul_add, ← mul_add, matrix_linear_eq_lem_1994 h h']
  have n {M : CoreArithmeticNs3798 p m} (hM : M.FG) := (S.matrix_linear_eq_lem_4984 (ι := ι) hγ hM).2.2
  have e {M M' : CoreArithmeticNs3798 p m} (hM : M'.FG) (le : M ≤ M') := S.core_arithmetic_eq_lem_20498 (ι := ι) hγ hM le
  set x := S.IsMatrixLinearExistsPred640 γ ι N
  set y := S.IsMatrixLinearExistsPred640 γ ι N'
  set s := S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N')
  set i := S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N')
  have le := S.core_arithmetic_le_lem_1078 (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (matrix_linear_eq_lem_13260 h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    convex_measure_le_lem_3988 x y, convex_measure_le_lem_3988 s i, convex_measure_le_lem_3684 (x ⊞₂ y) s i, convex_measure_le_lem_3684 s x y, convex_measure_le_lem_3684 i x y,
    convex_measure_eq_lem_500 (x ⊞₂ y) s, convex_measure_eq_lem_500 (x ⊞₂ y) i, convex_measure_eq_lem_500 x s, convex_measure_eq_lem_500 y s, convex_measure_eq_lem_500 i s,
    abs_le_lem_16 (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem core_arithmetic_eq_lem_6912 (h : N.FG) (h' : N'.FG) :
    tensorLiouvilleDef_126 (S.IsMatrixLinearExistsPred640 γ ι N) (S.IsMatrixLinearExistsPred640 γ ι N') = primeIntegralPrimeDef p γ γ * logDef_34 (N ⊓ N') ⊥ :=
  (S.core_arithmetic_eq_lem_4490 hγ h h').1

theorem core_arithmetic_eq_lem_21074 (h : N.FG) (h' : N'.FG) :
    S.IsMatrixLinearExistsPred640 γ ι N ⊞₂ S.IsMatrixLinearExistsPred640 γ ι N' = S.IsMatrixLinearExistsPred640 γ ι (N ⊔ N') ⊞₂ S.IsMatrixLinearExistsPred640 γ ι (N ⊓ N') :=
  (S.core_arithmetic_eq_lem_4490 hγ h h').2

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
