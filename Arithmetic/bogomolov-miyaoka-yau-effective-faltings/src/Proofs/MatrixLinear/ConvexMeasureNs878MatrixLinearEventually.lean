module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeTendstoCardLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

section ConvexMeasureNs198
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {B : ConvexMeasureNs198 p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : ArtinGaloisStruct14 p}
theorem matrix_linear_eventually_lem_150 (i : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem matrix_linear_prop_lem_772 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) {i : ℕ} (hd : d i ≠ 0) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  convex_measure_eq_lem_526 (B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hd) ((hy.convex_measure_ne_zero_lem_166 hγ).2.2 d _ (matrix_linear_eventually_lem_150 i) hd)
theorem matrix_linear_eq_lem_5156 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) (hy' : B.ConvexMeasureNs1268 y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [convex_measure_eq_lem_5090 _ y', convex_measure_eq_lem_5090 y y', CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hi) (matrix_linear_prop_lem_772 hγ hy' hi)
    (matrix_linear_prop_lem_772 hγ hy hi)]
theorem matrix_linear_eq_of_lin_indep_zmod_lem_4 (hγ : ConvexMeasureNs1140 p γ) (hy : B.ConvexMeasureNs1268 y) (hy' : B.ConvexMeasureNs1268 y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have matrix_linear_eq_lem_3368 := B.matrix_linear_eq_lem_3368 hγ (matrix_linear_eventually_lem_150 i) hd
  have par : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, convex_measure_eq_lem_500, B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ ind, B.integral_eq_zero_lem_22 hγ hγ (matrix_linear_eventually_lem_150 i) ne hd', add_zero]
  rw [convex_measure_eq_lem_5090, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (matrix_linear_prop_lem_772 hγ hy' hd) par) (matrix_linear_prop_lem_772 hγ hy hd),
    matrix_linear_eq_lem_5156 hγ hy' hy ne, convex_measure_eq_lem_5090 y' y, convex_measure_eq_lem_5090 (B.F γ d),
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (matrix_linear_prop_lem_772 hγ (B.abs_ne_zero_lem_122.cone.box _ hy _ hy') hd) par]
end ConvexMeasureNs198

omit [Fact p.Prime] in
theorem matrix_linear_prop_of_disjoint_lem_2 {γ : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : towerBound}
    (h : IsTensorLiouvilleLtPred J a b) : IsTensorLiouvilleLtPred J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem MatrixLinearNs2860.coreArithmeticDef_824 (hΦ : MatrixLinearNs2860 O u Φ) : ConvexMeasureConeNs14 Φ := by
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j 2
  have p₁ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) (integral_eq_lem_66 (p := p) η l)
  have p₂ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η l) (ConvexMeasureNs1140.const (p := p) 0)
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  have sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ Φ (IsConvexMeasureLePred150 D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.convex_measure_prop_lem_1182 (convex_measure_prop_lem_528 (convex_measure_eq_lem_2480 p₁).eqv (convex_measure_eq_lem_2480 p₂).eqv g₀.deriv_norm_eventually_lem))).trans hΦ.sum_ne_zero_of_abs_lem
  simpa using sum_ne_zero_of_abs_lem.coreArithmeticDef_824 R.matrix_linear_eq_lem_3368 ((abs_prop_lem_42 R.matrix_linear_eq_lem_3368).box _ (R.convex_measure_prop_lem_670 D p₁ two_pos) _ (R.convex_measure_prop_lem_670 D p₂ one_lt_two))
    (convex_measure_prop_lem_1776 (convex_measure_eq_lem_2480 p₁) (convex_measure_eq_lem_2480 p₂) g₀.deriv_norm_eventually_lem) R.inv 0

include h hG
theorem matrix_linear_mem_lem_1320 (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : O.T.b.convexMeasureDef_370 g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, (convex_measure_ne_lem_26 h hG).eqv _ _ (submodule_zmod_eq_lem_20 ha), matrix_linear_eq_lem_8320]
theorem MatrixLinearNs2860.move (hΦ : MatrixLinearNs2860 O u Φ) (g : MatrixLinearNs806 p j) : rho _ convexMeasureDef_470 g • Φ ∈ MatrixLinearFramesNs G g {0, 1} (PolynomialRingsNs1156 η l) ∧
    O.matrixLinearDef_1292 (rho _ convexMeasureDef_470 g • Φ) = convexMeasureDef_500 O (matrix_linear_exists_lem g 0) (matrix_linear_exists_lem g 1) ∧ (matrixLinearDef_534 g 0 1).ArtinGaloisNs2186 (rho _ convexMeasureDef_470 g • Φ) := by
  refine ⟨by simpa using MatrixLinearFramesNs.move h hG hΦ.matrix_linear_eq_lem_2250 g, ?_, by simpa [WittSubspaceNs122.ArtinGaloisNs2186, matrixLinearDef_534] using hΦ.on⟩
  rw [ConvexMeasureNs1798.matrixLinearDef_1292, ← convex_measure_eq_lem_3716, ← O.T.tendsto_eq_lem_162, ← ConvexMeasureNs1798.matrixLinearDef_1292, hΦ.matrixLinearDef_1292, convexMeasureDef_500, convexMeasureDef_500, ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 0),
    ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 1), ← O.core_arithmetic_eq_lem_21950 h hG (integral_eq_lem_66 η l) g (matrix_linear_ne_zero_lem_162 0)]
  simp only [ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]

theorem matrix_linear_mem_lem_408 (O : ConvexMeasureNs1798 D η l G) (g : MatrixLinearNs806 p j) (a : ℕ) : G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ∈ IsAbsExistsPred384 G g :=
  matrix_linear_mem_lem_1918 ((O.convex_measure_prop_lem_1486 h hG).integral_eq_lem_192 h hG g a)
theorem matrix_linear_eq_lem_4738 (g : MatrixLinearNs806 p j) (a b c d : ℕ) : (O.G' (matrix_linear_exists_lem g a) ⊞₂ O.G' (matrix_linear_exists_lem g b)) ⊞₂ (O.G' (matrix_linear_exists_lem g c) ⊞₂ O.G' (matrix_linear_exists_lem g d)) =
    O.matrixLinearDef_1292 ((G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) ⊞₂
      (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g c)) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g d)))) := by
  have mem := matrix_linear_mem_lem_408 h hG O g
  have cone := (closed_eq_lem_12 h hG g).1
  rw [ConvexMeasureNs1798.matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (mem a) (mem b)).2.1, (matrix_linear_eq_lem_7658 h hG O.T (mem c) (mem d)).2.1]

theorem matrix_linear_eq_lem_8574 (i : ℕ) :
    convexMeasureDef_500 O (convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3)) ⊞₂ convexMeasureDef_500 O (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) =
      convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1) ⊞₂ convexMeasureDef_500 O (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) := by
  have hψ := integral_eq_lem_66 (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have abs_le_lem_984 : ∀ {a b : IsSubmoduleIffPred42 p j}, zmodZmodDef_66 a ≠ 0 → zmodZmodDef_66 b ≠ 0 → O.Z.ConvexMeasureNs1268 (PolynomialRingsNs1156 η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.abs_ne_zero_lem_122.cone.smul _ _ (zmod_eq_lem_130 O h hG ha hb)
  have ind := lin_indep_zmod_eq_lem_8 (matrixLinearDef_762 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have matrix_linear_ne_zero_lem_490 : LinearIndependent (ZMod p) ![zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j), zmodZmodDef_66 (convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j)] :=
    lin_indep_zmod_eq_lem_8 1 (by omega)
  have V := matrix_linear_eq_lem_4738 (O := O) h hG (matrixLinearDef_762 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := matrix_linear_eq_lem_4738 (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.zmod_lt_lem_36 h j.le_succ).2.1
  have e := convex_measure_prop_lem_1134 (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG).eqv (convex_measure_ne_lem_26 h hG).eqv flat flat _ _
    ((prime_disjoint_ne_lem_2 zero_ne_one).mvpoly_poly_eq_lem_28 (prime_disjoint_ne_lem_2 (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_eq_lem_14 (by omega))).deriv_norm_eventually_lem
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160] at V
  rw [convexMeasureDef_500, convexMeasureDef_500, convexMeasureDef_500, matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (b₀ ▸ matrix_linear_ne_zero_lem_426 _ 0) (b₁ ▸ matrix_linear_ne_zero_lem_426 _ 1))
      (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) ind (i := 0) (by simp [zmod_eq_lem_568, zmod_eq_lem_800]) (by simp [zmod_eq_lem_800]),
    matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) matrix_linear_ne_zero_lem_490 (i := 0)
      (by simp [zmod_eq_lem_800]) (by simp [zmod_eq_lem_800]), zmod_eq_lem_568, O.Z.convex_measure_eq_of_lin_indep_zmod_lem_2 hψ matrix_linear_ne_zero_lem_490, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, V]
  exact congrArg₂ (fun x y => PolynomialRingsNs1156 η l • x ⊞₂ y) ((congrArg O.matrixLinearDef_1292 e).trans V'.symm) rfl

theorem MatrixLinearNs2860.flat (hΦ : MatrixLinearNs2860 O u Φ) (i : ℕ) : rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ =
    Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := matrix_linear_ne_lem_46 (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) := by rw [matrix_linear_ne_lem_118, c₀, ← a₀]
  have e₁ : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) := by rw [matrix_linear_ne_lem_118, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (matrixLinearDef_1612 p j i)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_eq_hyp_8108 := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (g' := 1) c₀ c₁) m₂
  have sp : IsMultiplicativeSpectrumPoint (matrixLinearDef_762 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = IsMultiplicativeSpectrumPoint 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => supp_iff_lem_4 (1 : MatrixLinearNs806 p j) hl
    have core_arithmetic_eq_lem_3584 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => supp_iff_lem_4 (matrixLinearDef_762 p j i) hl
    refine matrix_linear_eq_lem_6746 ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one core_arithmetic_eq_lem_3584 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at core_arithmetic_eq_lem_3584
      exact ⟨⟨(Submodule.add_mem_iff_left _ core_arithmetic_eq_lem_3584.2.1).1 core_arithmetic_eq_lem_3584.1.1,
        (Submodule.add_mem_iff_left _ core_arithmetic_eq_lem_3584.2.2).1 core_arithmetic_eq_lem_3584.1.2⟩, core_arithmetic_eq_lem_3584.2⟩
  rw [← dist_eq_zero, ← (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG sp (MatrixLinearFramesNs.box h hG lin_indep_submodule_disjoint_exists_lem m₃ m₄)))
      (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.box h hG lin_indep_submodule_disjoint_exists_lem hΦ.matrix_linear_eq_lem_2250 h_eq_hyp_8108))).1, (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 m₃) (MatrixLinearFramesNs.convex_measure_mem_lem_182 m₄)).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (MatrixLinearFramesNs.convex_measure_mem_lem_182 h_eq_hyp_8108)).2.1, dist_eq_zero]
  change O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _ = O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _
  rw [g₁, g₂, hΦ.matrixLinearDef_1292, e₀, e₁, c₀, c₁, matrix_linear_eq_lem_8574 h hG]

theorem MatrixLinearNs2860.polynomial_rings_exists_lem (hΦ : MatrixLinearNs2860 O u Φ) : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, log_eventually_lem_8⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I
  replace log_eventually_lem_8 := log_eventually_lem_8 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := matrix_linear_ne_lem_46 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  have convexMeasureDef_456 := prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : towerBound → Γ}, convex_measure_eq_lem_1760 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hI log_eventually_lem_8.symm convexMeasureDef_456.matrix_linear_eq_of_finrank_lem)
  have polynomial_rings_iff_lem_290 := matrix_linear_eq_lem_9986 (g := matrixLinearDef_1612 p j i) (by omega) c₂ c₃ c₄
  have cov' := matrix_linear_eq_lem_9986 (g := matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [matrix_linear_ne_lem_118, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [matrix_linear_ne_lem_118, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [matrix_linear_ne_lem_118, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := matrix_linear_ne_lem_56 (matrixLinearDef_1612 p j i) zero_ne_one
  have is' := matrix_linear_ne_lem_56 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, c₀, c₁, ← matrix_linear_exists_lem, ← matrix_linear_exists_lem, a₀, a₁, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160] at is'
  have on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ) :=
    convex_measure_iff_lem_40.1 ((WittSubspaceNs122.convex_measure_iff_lem_140 (is.symm.trans convexMeasureDef_456.is) polynomial_rings_iff_lem_290 _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ = rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ :=
    convex_measure_eq_lem_5144 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ matrix_linear_prop_of_disjoint_lem_2 hI log_eventually_lem_8 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [convex_measure_eq_lem_3814] at e
  rw [fixed, on γ I hI log_eventually_lem_8, hΦ.flat h hG i] at e
  have off := hΦ.on.IsTensorLiouvilleLtPred (W := W) (disjoint_eq_lem_14 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (convex_measure_eq_lem_6892 (hΦ.coreArithmeticDef_824.g _) (convex_measure_iff_lem_40.2 on) (convex_measure_iff_lem_262.2 (off.g hI log_eventually_lem_8)) (convex_measure_iff_lem_262.2 off)).1,
    convex_measure_eq_lem_5090, ← e, convex_measure_eq_lem_5090, dist_self]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
