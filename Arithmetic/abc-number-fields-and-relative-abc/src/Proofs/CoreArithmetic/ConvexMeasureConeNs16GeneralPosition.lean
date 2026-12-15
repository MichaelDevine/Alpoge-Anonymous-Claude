module
public import Proofs.ConvexMeasure.ConvexMeasureConeNs16OneConvexMeasureLt
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n j j' : ℕ}

inductive GeneralPosition (D : ConvexMeasureNs90 W) (E : towerBound → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | mvpoly_poly_ideal_eq_zero_lem_10 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {j : ℕ} (hj : j ≤ n) :
      GeneralPosition D E ((L.G j).up n E) (low D n (convexMeasureDef_566 η l) j E)
  | top : GeneralPosition D E (IsMvpolyPolyIdealEqZeroPred12 W E) (IsMvpolyPolyIdealEqZeroPred12 W E)

structure ConvexMeasureNs1988 (D : ConvexMeasureNs90 W) (γ : ℝ → ℝ≥0) (X : ∀ j, ConvexMeasureNs1340 W j) : Prop where
  convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p γ
  span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : towerBound → ZMod (p ^ n)⦄, MatrixLinearNs1134 E → Span (GeneralPosition D E) ((X j).up n E) (low D n γ j E)
  eqv : ∀ j, Eqv (X j)
  unit : ∀ j (β : (ZMod (p ^ j))ˣ) E, MatrixLinearNs1134 E → X j (fun ω => β * E ω) = X j E
  sh : ∀ (n j j' : ℕ) (i : Fin 2), j ≤ n → j' ≤ n → j ≤ j' + i →
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((X j).up n) ((X j').up n)

variable {D : ConvexMeasureNs90 W} [W.IsDense] {E : towerBound → ZMod (p ^ n)} {γ γ' : ℝ → ℝ≥0} {X X' : ∀ j, ConvexMeasureNs1340 W j}

omit [W.IsDense] in
theorem core_arithmetic_le_lem_6284 (x : ConvexMeasureNs1340 W j) : x.up j = x := funext fun _ => congrArg x (funext fun _ => zmod_le_lem_66 _)

theorem core_arithmetic_eq_lem_19550 (hp : 7 ≤ p) (hE : MatrixLinearNs1134 E) (h : ConvexMeasureNs1140 p γ) (hj : j ≤ n) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (low D n γ j E) = j * primeIntegralPrimeDef_2 p γ := by
  have one : IsMvpolyPolyIdealEqZeroPred12 W E = low D n 1 n E := by
    rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hE]
    exact CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i hi => by simp [IsConvexMeasureLtPred4, hi]) E
  rw [one, core_arithmetic_eq_lem_9036 hp hE CoreArithmeticNs2898.convex_measure_eq_lem_5646 h le_rfl, min_eq_right hj]
  simp [primeIntegralPrimeDef, primeIntegralPrimeDef_2]

variable (D) in
theorem ideal_eq_lem_98 (hp : 7 ≤ p) (hE : MatrixLinearNs1134 E) : ∃ h_step_hyp_16826, CoreArithmeticNs3794 (matrixDerivDef_4 W n E) h_step_hyp_16826 (CoreArithmeticNs2898.IsAbsZmodExistsPred D E) (GeneralPosition D E) := by
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := convex_measure_exists_lem_304 D hE
  have mass : ∀ {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) {j : ℕ} (hj : j ≤ n),
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (low D n (convexMeasureDef_566 η l) j E) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) ((L.G j).up n E) := fun h L j hj => by
    rw [core_arithmetic_eq_lem_19550 hp hE (convex_measure_eq_lem_6614 _ _) hj, ((L.good j).zmod_lt_lem_36 h hj).2.2.2.2.1 E hE, primeIntegralPrimeDef_2, h.integral_eq_lem_82.1]
  refine ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, CoreArithmeticNs2898.convex_measure_eq_lem_5932 hE, polynomial_rings_prop_lem_2038, fun x y hx => ?_, fun x y hx => ?_, fun x y x' y' hx hx' => ?_⟩
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 h hI L hj => exact core_arithmetic_mem_of_matrix_lem_40 (convex_measure_eq_lem_6614 _ _) _
    | top => exact ⟨_, fun _ => CoreArithmeticNs2898.convex_measure_eq_lem_5646, (convex_measure_eq_of_zmod_lem_620 hE).symm⟩
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 h hI L hj => exact convex_measure_le_lem_2632 h L hj hE
    | top => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 h hI L hj =>
      cases hx' with
      | mvpoly_poly_ideal_eq_zero_lem_10 h' hI' L' hj' =>
        rw [convex_measure_eq_lem_6526 h h' hI hI' L L' hj hj' hE, core_arithmetic_eq_lem_9036 hp hE (convex_measure_eq_lem_6614 _ _) (convex_measure_eq_lem_6614 _ _) hj]
      | top => rw [convex_measure_eq_lem_500, mass h L hj, convex_measure_eq_lem_500]
    | top =>
      cases hx' with
      | mvpoly_poly_ideal_eq_zero_lem_10 h' hI' L' hj' => exact (mass h' L' hj').le
      | top => exact le_rfl

namespace ConvexMeasureNs1988
variable (hp : 7 ≤ p) (F : ConvexMeasureNs1988 D γ X)
include hp F
theorem sum_ne_zero_of_abs_lem (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) ((X j).up n E) (low D n γ j E) :=
  let ⟨_, G⟩ := ideal_eq_lem_98 D hp hE
  G.abs_eq_lem_1380 (F.span hj hE)
theorem integral_eq_lem_164 (F' : ConvexMeasureNs1988 D γ' X') (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((X j).up n E) ((X' j').up n E) = tensorLiouvilleDef_126 (low D n γ j E) (low D n γ' j' E) :=
  let ⟨_, G⟩ := ideal_eq_lem_98 D hp hE
  G.core_arithmetic_eq_lem_8956 (F.span hj hE) (F'.span hj' hE)
theorem mass_2 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) ((X j).up n E) = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (low D n γ j E) :=
  let ⟨_, G⟩ := ideal_eq_lem_98 D hp hE
  G.core_arithmetic_eq_lem_8956 (.gen .top) (F.span hj hE)
theorem convex_measure_eq_lem_124 (F' : ConvexMeasureNs1988 D γ' X') (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    dist ((X j).up n E) ((X' j).up n E) = dist (low D n γ j E) (low D n γ' j E) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266,
    F.integral_eq_lem_164 hp F hj hj hE, F'.integral_eq_lem_164 hp F' hj hj hE, F.integral_eq_lem_164 hp F' hj hj hE]
end ConvexMeasureNs1988

theorem core_arithmetic_prop_lem_2202 (hp : 7 ≤ p) (hE : MatrixLinearNs1134 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, ConvexMeasureNs1140 p (δ i)) {x : W.M.F}
    (h : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) x (convexMeasureDef_818 D n δ E)) : ConvexMeasureConeNs14 x := by
  simpa using (MatrixLinearExpansionNs.zmodZmodDef_58 hE (by omega) hδ h).1 0

theorem ConvexMeasureNs1988.convex_measure_eq_lem_1910 (hp : 7 ≤ p) (F : ConvexMeasureNs1988 D γ X) (hj : j ≤ n) : ConvexMeasureStruct116 ((X j).up n) :=
  ⟨(F.eqv j).comp (inj_zmod_eq_lem_18 hj), fun _ hE => core_arithmetic_prop_lem_2202 hp hE (zmod_le_lem_18 F.convex_measure_ne_zero_lem_166 j) (F.sum_ne_zero_of_abs_lem hp hj hE)⟩

theorem core_arithmetic_prop_lem_1846 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) : ConvexMeasureNs1988 D (convexMeasureDef_566 η l) L.G where
  convex_measure_ne_zero_lem_166 := convex_measure_eq_lem_6614 η l
  span _ _ hj _ _ := .gen (.mvpoly_poly_ideal_eq_zero_lem_10 h hI L hj)
  eqv j := (L.good j).convex_measure_eq_lem_1910.eqv
  unit j := (L.good j).unit
  sh _ _ _ i := zmod_prop_lem_58 h L i

theorem tensor_liouville_eq_lem_964 : ConvexMeasureNs1988 D 0 fun _ _ => 0 where
  convex_measure_ne_zero_lem_166 := CoreArithmeticNs2898.integrable_eq_zero_lem
  span n j _ E hE := by
    have : low D n 0 j E = 0 := by
      rw [← CoreArithmeticNs2898.convex_measure_eq_zero_lem_284 (D := D) hE]
      exact CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i _ => by simp [IsConvexMeasureLtPred4]) E
    rw [this]
    exact .zero
  eqv _ g _ _ := convex_measure_eq_zero_lem_972 g
  unit _ _ _ _ := rfl
  sh _ _ _ _ _ _ _ _ _ _ := rfl

theorem ConvexMeasureNs1988.smul (F : ConvexMeasureNs1988 D γ X) (c : ℝ≥0) : ConvexMeasureNs1988 D (c • γ) fun j E => c • X j E where
  convex_measure_ne_zero_lem_166 := F.convex_measure_ne_zero_lem_166.smul c
  span n j hj E hE := by
    have : low D n (c • γ) j E = c • low D n γ j E := by
      rw [low, low, ← CoreArithmeticNs2898.convex_measure_eq_lem_1366 hE (zmod_le_lem_18 F.convex_measure_ne_zero_lem_166 j)]
      exact CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i _ => by simp [IsConvexMeasureLtPred4]) E
    exact this ▸ (F.span hj hE).smul c
  eqv j g E hE := by rw [smul_comm, F.eqv j g E hE]
  unit j β E hE := by rw [F.unit j β E hE]
  sh n j j' i hj hj' hi := (F.sh n j j' i hj hj' hi).smul c

theorem convex_measure_eq_lem_528 {κ : ZMod (p ^ n)} {x x' y y' : ConvexMeasureNs1340 W n} (hx : ConvexMeasureStruct116 x) (hx' : ConvexMeasureStruct116 x')
    (hxx : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (x E ⊞₂ x' E)) (hy : Eqv y) (hy' : Eqv y') (s : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) (s' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x' y') :
    CoreArithmeticNs2898.PolynomialRingsNs1658 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := fun E E' hE => by
  have IsMvpolyPolyEqPred34 : ∀ {L}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L E') →
      (x L ⊞₂ x' L) ⊞₂ (y E' ⊞₂ y' E') = (x L ⊞₂ y E') ⊞₂ (x' L ⊞₂ y' E') := fun hL => by
    obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 hL
    exact (convex_measure_eq_lem_7626 ind (hx.coreArithmeticDef_824 _ h₁) (hx'.coreArithmeticDef_824 _ h₁) (hxx _ h₁) (hx.eqv.polynomial_rings_exists_lem h₁) (hx'.eqv.polynomial_rings_exists_lem h₁) (hy.polynomial_rings_exists_lem h₂)
      (hy'.polynomial_rings_exists_lem h₂)).2.2.symm
  beta_reduce
  rw [IsMvpolyPolyEqPred34 hE, IsMvpolyPolyEqPred34 (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE κ), s E E' hE, s' E E' hE]

theorem ConvexMeasureNs1988.box (hp : 7 ≤ p) (F : ConvexMeasureNs1988 D γ X) (F' : ConvexMeasureNs1988 D γ' X') : ConvexMeasureNs1988 D (γ + γ') fun j E => X j E ⊞₂ X' j E := by
  have span : ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : towerBound → ZMod (p ^ n)⦄, MatrixLinearNs1134 E →
      Span (GeneralPosition D E) ((X j).up n E ⊞₂ (X' j).up n E) (low D n (γ + γ') j E) := fun n j hj E hE => by
    have : low D n (γ + γ') j E = low D n γ j E ⊞₂ low D n γ' j E := by
      rw [low, low, low, ← (sum_integral_mem_of_zmod_lem_6 (zmod_le_lem_18 F.convex_measure_ne_zero_lem_166 j) (zmod_le_lem_18 F'.convex_measure_ne_zero_lem_166 j) 1 hE).1]
      exact CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i _ => by by_cases hi : i < j <;> simp [IsConvexMeasureLtPred4, hi]) E
    exact this ▸ (F.span hj hE).box (F'.span hj hE)
  exact {
    convex_measure_ne_zero_lem_166 := F.convex_measure_ne_zero_lem_166.add F'.convex_measure_ne_zero_lem_166
    span := span
    eqv j g E hE := by rw [convex_measure_eq_lem_3814, F.eqv j g E hE, F'.eqv j g E hE]
    unit j β E hE := by rw [F.unit j β E hE, F'.unit j β E hE]
    sh n j j' i hj hj' hi := convex_measure_eq_lem_528 (F.convex_measure_eq_lem_1910 hp hj) (F'.convex_measure_eq_lem_1910 hp hj)
      (fun E hE =>
        let ⟨_, G⟩ := ideal_eq_lem_98 D hp hE
        core_arithmetic_prop_lem_2202 hp hE (zmod_le_lem_18 (F.convex_measure_ne_zero_lem_166.add F'.convex_measure_ne_zero_lem_166) j) (G.abs_eq_lem_1380 (span hj hE)))
      (F.convex_measure_eq_lem_1910 hp hj').eqv (F'.convex_measure_eq_lem_1910 hp hj').eqv (F.sh n j j' i hj hj' hi) (F'.sh n j j' i hj hj' hi) }

variable (D) in
theorem matrix_prop_lem_24 (hp : 7 ≤ p) (h : CombinatoricsGraphNs812 p γ) {ε : ℝ} (hε : 0 < ε) : ∃ γ' X, ConvexMeasureNs1988 D γ' X ∧ primeIntegralPrimeDef_4 p γ γ' < ε := by
  obtain ⟨k, η, l, c, par, lt⟩ := sum_exists_lem_108 hp h hε
  obtain ⟨X, F⟩ : ∃ X, ConvexMeasureNs1988 D (∑ i, c i • convexMeasureDef_566 (η i) (l i)) X := by
    refine Finset.sum_induction _ (fun γ => ∃ X, ConvexMeasureNs1988 D γ X) (fun _ _ ⟨_, F⟩ ⟨_, F'⟩ => ⟨_, F.box hp F'⟩)
      ⟨_, tensor_liouville_eq_lem_964⟩ fun i _ => ?_
    obtain ⟨L⟩ := tensor_liouville_exists_lem_56 (D := D) (par i).1
    exact ⟨_, (core_arithmetic_prop_lem_1846 (par i).1 (par i).2 L).smul (c i)⟩
  exact ⟨_, X, F, lt⟩

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
