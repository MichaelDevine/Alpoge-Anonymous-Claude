module

public import Proofs.MatrixLinear.ConvexMeasureNs878FramesWittSubspace454
public import Proofs.ConvexMeasure.ConvexMeasureNs878ZmodNe10
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ}

theorem zmod_eq_lem_748 (c : ZMod p) : zmodZmodDef_58 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [zmodZmodDef_58, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem zmod_eq_lem_246 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using zmod_eq_lem_748 (p := p) (j := j) 1
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := Finsupp.ext fun l => zmod_eq_lem_190 (a l) (b l)
theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a :=
  Finsupp.ext fun l => zmod_le_lem_16 c (a l)
theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![zmodZmodDef_66 (matrix_linear_exists_lem g a), zmodZmodDef_66 (matrix_linear_exists_lem g b)] := by
  obtain ⟨c, -, hc, -⟩ := surj_zmod_exists_lem (p := p) (n := j)
  have := (lin_indep_zmod_prop_lem_8 (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, zmod_eq_lem_800]
theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (a : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g a) ≠ 0 := (lin_indep_zmod_eq_lem_8 g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem matrix_linear_prop_lem_2020 {g : MatrixLinearNs806 p j} {a b : ℕ} {x : IsSubmoduleIffPred42 p j} (h : x ∈ IsMultiplicativeSpectrumPoint g {a, b}) :
    IsConvexMeasureEqPred184 (artinGaloisDef_1418 x) (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) := by
  rw [IsMultiplicativeSpectrumPoint, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112, norm_eq_lem_112]
  exact convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) fun y => c * y.1 + c' * y.2

abbrev IsNormLePred22 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZmodPrimeDef_2 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, IsNormLePred22 j (6 : ZMod p); 1, IsNormLePred22 j (2 : ZMod p)]
theorem zmod_eq_lem_82 (h : ConvexMeasureNs1122 p η l) : IsUnit (IsNormLePred22 j (6 : ZMod p) - IsNormLePred22 j (2 : ZMod p)) := by
  rw [prime_zmod_iff_lem_2]
  intro e
  have := zmod_eq_lem_190 (IsNormLePred22 j (6 : ZMod p) - IsNormLePred22 j (2 : ZMod p)) (IsNormLePred22 j (2 : ZMod p))
  rw [e, sub_add_cancel, zmod_eq_lem_748, zmod_eq_lem_748] at this
  exact zmod_ne_zero_lem_140 h (by linear_combination this)
theorem matrix_det_eq_lem_96 (h : ConvexMeasureNs1122 p η l) : IsUnit (matrixZmodPrimeDef_2 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZmodPrimeDef_2, Matrix.det_fin_two_of]
  simpa using (zmod_eq_lem_82 h).neg

structure Base (g : MatrixLinearNs806 p j) : Prop where
  complex_analytic_ne_zero_lem_6 : matrix_linear_exists_lem g 0 + IsNormLePred22 j (6 : ZMod p) • matrix_linear_exists_lem g 1 = convexMeasureDef_40 0
  two : matrix_linear_exists_lem g 0 + IsNormLePred22 j (2 : ZMod p) • matrix_linear_exists_lem g 1 = convexMeasureDef_40 1
  sp : IsMultiplicativeSpectrumPoint g {0, 1} = IsMultiplicativeSpectrumPoint 1 {0, 1}

theorem polynomial_rings_exists_lem_776 (h : ConvexMeasureNs1122 p η l) : ∃ g : MatrixLinearNs806 p j, Base g := by
  obtain ⟨k, hk⟩ := zmod_eq_of_lin_indep_lem_2 (p := p) (n := j)
    ![convexMeasureDef_40 0 + IsNormLePred22 j (6 : ZMod p) • convexMeasureDef_40 1, convexMeasureDef_40 0 + IsNormLePred22 j (2 : ZMod p) • convexMeasureDef_40 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ArtinGaloisStruct14 p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (zmod_ne_zero_lem_140 h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_800, zmod_eq_lem_748, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have complex_analytic_ne_zero_lem_6 : matrix_linear_exists_lem k⁻¹ 0 + IsNormLePred22 j (6 : ZMod p) • matrix_linear_exists_lem k⁻¹ 1 = convexMeasureDef_40 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : matrix_linear_exists_lem k⁻¹ 0 + IsNormLePred22 j (2 : ZMod p) • matrix_linear_exists_lem k⁻¹ 1 = convexMeasureDef_40 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, complex_analytic_ne_zero_lem_6, two, matrix_linear_eq_lem_6746 ?_ ?_⟩
  · obtain ⟨u, hu⟩ := zmod_eq_lem_82 (j := j) h
    have m₁ : matrix_linear_exists_lem k⁻¹ 1 ∈ IsMultiplicativeSpectrumPoint (1 : MatrixLinearNs806 p j) {0, 1} := by
      have : matrix_linear_exists_lem k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (convexMeasureDef_40 0 - convexMeasureDef_40 1) := by
        rw [← complex_analytic_ne_zero_lem_6, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (supp_iff_lem_4 1 (l := 0) (by simp)) (supp_iff_lem_4 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq complex_analytic_ne_zero_lem_6 ▸ sub_mem (supp_iff_lem_4 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show convexMeasureDef_40 0 ∈ _ from complex_analytic_ne_zero_lem_6 ▸ add_mem (supp_iff_lem_4 _ (by simp)) (Submodule.smul_mem _ _ (supp_iff_lem_4 _ (by simp))),
      show convexMeasureDef_40 1 ∈ _ from two ▸ add_mem (supp_iff_lem_4 _ (by simp)) (Submodule.smul_mem _ _ (supp_iff_lem_4 _ (by simp)))⟩

namespace Base
variable {g : MatrixLinearNs806 p j} (hg : Base g)
include hg
theorem zmod_eq_lem_146 : zmodDef_278 p j 0 = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + IsNormLePred22 j (6 : ZMod p) * artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := by
  rw [zmodDef_278, ← hg.complex_analytic_ne_zero_lem_6, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
theorem zmod_eq_lem_1090 : zmodDef_278 p j 1 = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + IsNormLePred22 j (2 : ZMod p) * artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := by
  rw [zmodDef_278, ← hg.two, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
theorem schemes_curves_eq_zero_of_submodule_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixZmodPrimeDef_2 p j 0) ![artinGaloisDef_1418 (matrix_linear_exists_lem g 0), artinGaloisDef_1418 (matrix_linear_exists_lem g 1)] = zmodDef_278 p j 0 := by
  rw [hg.zmod_eq_lem_146]; funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, matrixZmodPrimeDef_2]
theorem polynomial_rings_eq_lem_2424 : matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixZmodPrimeDef_2 p j 1) ![artinGaloisDef_1418 (matrix_linear_exists_lem g 0), artinGaloisDef_1418 (matrix_linear_exists_lem g 1)] = zmodDef_278 p j 1 := by
  rw [hg.zmod_eq_lem_1090]; funext ω; simp [matrix_linear_prop_of_mvpoly_poly_lem_16, matrixZmodPrimeDef_2]
theorem convex_measure_eq_lem_7476 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) (coreArithmeticDef_2466 p j 0 1) := fun a b e =>
  Prod.ext (matrix_linear_prop_lem_2020 (g := 1) (hg.sp ▸ supp_iff_lem_4 g (by simp)) a b e) (matrix_linear_prop_lem_2020 (g := 1) (hg.sp ▸ supp_iff_lem_4 g (by simp)) a b e)
theorem zmod_eq_lem_452 : absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← zmod_eq_lem_800 (j := j), ← hg.complex_analytic_ne_zero_lem_6, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_748]; rfl
theorem zmod_eq_lem_1008 : absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← zmod_eq_lem_800 (j := j), ← hg.two, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_748]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem matrix_linear_eq_lem_2584 {a : towerBound → Γ} {b : towerBound → Δ} {c : towerBound → Θ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 a b) c)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 b (mvpoly_poly_eq_lem_28 a c)) :=
  convex_measure_prop_of_bij_lem_18 h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem matrix_linear_eq_lem_2750 [W.IsDense] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {L A : towerBound → Γ} {Y : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 L Y) A)) {y : W.M.F}
    (hN : ConvexMeasureConeNs14 y) (hy : ConvexMeasureConeNs2 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A = (y ⊞₂ x L) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A := by
  obtain ⟨-, u, i⟩ := convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_2584 h)
  obtain ⟨h_step_hyp_62058, core_arithmetic_mem_lem_1174, -⟩ := convex_measure_iff_lem_102.1 u
  have coreArithmeticDef_1330 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L A) (ϱ • IsMvpolyPolyIdealEqZeroPred12 W A) := ((closed_abs_eq_lem_2 A).1.smul ϱ _ (convex_measure_eq_lem_6708 core_arithmetic_mem_lem_1174.1)).mono (inj_eq_lem_156 L A)
  rw [← (convex_measure_eq_lem_3186 i hN hy ((hx.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 u)).1).mono
      (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 L A) fun x => x.1 + x.2)) coreArithmeticDef_1330).2,
    ← (convex_measure_eq_lem_3186 i hN hy ((hx.polynomial_rings_exists_lem h_step_hyp_62058).mono (convex_measure_eq_lem_7102 L A)) coreArithmeticDef_1330).2, hle L A u]
end Shift

variable {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}
structure CoreArithmeticNs2430 (O : ConvexMeasureNs1798 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u
  integral_eq_lem_192 : MatrixLinearNs606 G 1 (sumDef_346 {0, 1} c) u
  matrixLinearDef_1292 : O.matrixLinearDef_1292 u = c • (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u (matrix_linear_le_lem_12 D η l j c a (zmodDef_278 p j 0) ⊞₂ matrix_linear_le_lem_12 D η l j c a' (zmodDef_278 p j 1))
  shift : ∃ τ : convexMeasureDef_312, convex_measure_eq_lem_1760 τ (zmodDef_278 p j 0) = (fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) ∧
    convex_measure_eq_lem_1760 τ (zmodDef_278 p j 1) = (fun ω => zmodDef_278 p j 1 ω + zmodDef_278 p j 2 ω) ∧ convex_measure_eq_lem_1760 τ (zmodDef_278 p j 2) = zmodDef_278 p j 2 ∧
    τ • (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) ⊞₂ u) = c • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) ⊞₂ u

theorem matrix_linear_ne_lem_4 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (zmodDef_278 p j 2)) :=
  ((prime_disjoint_ne_lem_2 zero_ne_one).mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_2302 2) (by simp [IsPrimeIffPred4, prime_iff_lem_12])).deriv_norm_eventually_lem

variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem measurable_eq_lem_178 (g : MatrixLinearNs806 p j) {a b : ℕ} (hab : a ≠ b) : O.G' (matrix_linear_exists_lem g a) ⊞₂ O.G' (matrix_linear_exists_lem g b) = O.matrixLinearDef_1292 (convexMeasureDef_164 G g {a, b}) := by
  rw [convexMeasureDef_164, convex_measure_eq_lem_6586 hab]
  exact (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g a))
    (matrix_linear_mem_lem_1918 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g b))).2.1.symm

variable {O}
theorem polynomial_rings_mem_of_has_deriv_deriv_lem {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) {S : Set ℝ} (hS : MeasurableSet S) {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : MatrixLinearNs806 p j} (hg : Base g) :
    CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) (zmodDef_6 p (zmodDef_28 p)
      (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) (6 : ZMod p)) := by
  have hE := matrix_linear_eq_lem_14012 g zero_ne_one
  have ny := core_arithmetic_eq_lem_6528 (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910 l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)))
      (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) v) := fun v =>
    (convex_measure_prop_lem_528 hx.convex_measure_eq_lem_1910.eqv ny.eqv (matrix_linear_prop_of_zmod_lem_22 hE v).1).mono (matrix_linear_prop_of_zmod_lem_22 hE v).2.1
  refine ⟨((card_abs_zmod_mem_lem _).fib _ _ _ fun v _ => fix v).mono hg.convex_measure_eq_lem_7476, matrix_linear_mem_lem_2004 h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := MatrixLinearNs606.convex_measure_eq_lem_120 h hG (zmodDef_28 p) (fun v _ => (hx.convex_measure_eq_lem_2030 h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [matrix_linear_eq_lem_12558 zero_ne_one, primeCardDef, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.card_eq_of_zmod_lem_22 h hG, hb.polynomial_rings_mem_of_has_deriv_deriv_lem _ _ _ _ (lin_indep_zmod_eq_lem_8 g zero_ne_one) S hS, hg.zmod_eq_lem_452, hg.zmod_eq_lem_1008,
      measurable_eq_lem_178 O h hG g zero_ne_one, matrix_linear_eq_of_submodule_zmod_lem h hG g 1 _ _ hg.sp, ← measurable_eq_lem_178 O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.convex_measure_eq_of_card_lem_6 h hG hE (zmodDef_28 p) (card_zmod_ne_lem_8 h).ge (zmod_ne_zero_lem_44 h)).1
    have n₂ := schemes_curves_eq_lem_1104 D (by linarith [h.val_fld_5902]) hE (matrix_det_eq_lem_96 h)
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l) (hb.hp.convex_measure_prop_of_measurable_lem_4 hS))
      (convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l) (hb.hm.convex_measure_prop_of_measurable_lem_4 hS))
    have e := (convex_measure_eq_of_matrix_zmod_lem_4 (W := W) (convex_measure_eq_lem_430 hE) _ (matrix_det_eq_lem_96 h)).1
    rw [zmodDef_30, zmodDef_30, convex_measure_eq_lem_4176, convex_measure_eq_lem_4176, hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424] at e
    rw [hb.zmod_eq_of_measurable_lem D h hS _ hE, zmodDef_30, convex_measure_eq_lem_4176] at n₁
    rw [hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424] at n₂
    simp only [matrixZmodPrimeDef_2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zmod_eq_lem_246, zmod_eq_lem_748] at n₂
    rw [convexMeasureDef_122, e]
    exact convex_measure_eq_lem_3854 n₁ (convex_measure_eq_lem_5956 n₂)
  · obtain ⟨-, core_arithmetic_mem_lem_1174, iA⟩ := convex_measure_iff_lem_102.1 (matrix_linear_ne_lem_4 (p := p) (j := j))
    have i := iA.mono hg.convex_measure_eq_lem_7476 fun _ _ e => e
    have u₃ := convex_measure_iff_lem_102.2 ⟨hE, core_arithmetic_mem_lem_1174, i⟩
    obtain ⟨h_step_hyp_17554, -, iX⟩ := convex_measure_iff_lem_102.1 (u₃.comp (convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _)) :
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (zmodDef_278 p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_17554 iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 0) (τ.1.symm ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + zmodDef_278 p j 2 ω := congrFun t₁
    have artinGaloisDef_682 : ∀ ω, artinGaloisDef_1418 (matrix_linear_exists_lem g 1) (τ.1.symm ω) = artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have artinGaloisDef_970 : convex_measure_eq_lem_1760 τ (zmodDef_278 p j 2) = zmodDef_278 p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, artinGaloisDef_970, ?_⟩
    · rw [hg.zmod_eq_lem_146]; funext ω; simp only [Function.comp_apply, tX, artinGaloisDef_682]; ring
    · rw [hg.zmod_eq_lem_1090]; funext ω; simp only [Function.comp_apply, tX, artinGaloisDef_682]; ring
    rw [convex_measure_eq_lem_5090, primeCardDef, ← card_eq_of_zmod_lem_28 core_arithmetic_mem_lem_1174 i.symm _ _ fun v _ => fix v]
    refine (abs_mem_lem_334 {τ}).fib _ _ _ (fun v core_arithmetic_eq_lem_15176 _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    obtain ⟨h_step_hyp_62058, fL, -⟩ := matrix_linear_prop_of_zmod_lem_22 hE (s : OnePoint (ZMod p))
    obtain ⟨h_step_hyp_2334, h_step_hyp_19500, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_62058
    have h_step_hyp_60490 : convex_measure_eq_lem_1760 τ (absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p))) =
        fun ω => absZmodDef_14 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p)) ω + zmodDef_278 p j 2 ω := by
      funext ω; simp only [absZmodDef_14, Function.comp_apply, tX, artinGaloisDef_682]; ring
    rw [e, Function.Embedding.coeFn_mk, convexMeasureDef_462, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, hx.convex_measure_eq_lem_1910.eqv τ _ h_step_hyp_2334, ny.eqv τ _ h_step_hyp_19500, smul_comm, convex_measure_eq_lem_5350 τ core_arithmetic_mem_lem_1174.1,
      artinGaloisDef_970, h_step_hyp_60490, show convex_measure_eq_lem_1760 τ (absZmodDef_26 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) (s : OnePoint (ZMod p))) = _ from funext artinGaloisDef_682,
      convex_measure_eq_lem_5090 (x _), convex_measure_eq_lem_5090 (x _)]
    exact matrix_linear_eq_lem_2750 hx.convex_measure_eq_lem_1910.eqv hx.le (convex_measure_iff_lem_102.2 ⟨h_step_hyp_62058, core_arithmetic_mem_lem_1174, i.mono fL fun _ _ e => e⟩) (ny.coreArithmeticDef_824 _ h_step_hyp_19500)
      (ny.eqv.polynomial_rings_exists_lem h_step_hyp_19500)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
