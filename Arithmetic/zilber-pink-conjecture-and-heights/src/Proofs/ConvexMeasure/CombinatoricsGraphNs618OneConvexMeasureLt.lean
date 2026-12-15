module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ComputableEq18
import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe14
import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe
import all Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def IsConvexMeasureLtPred4 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : ConvexMeasureNs90 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : ConvexMeasureNs1340 W n := convexMeasureDef_818 D n (IsConvexMeasureLtPred4 γ j)

theorem zmod_le_lem_18 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureLtPred4 γ j i) := by
  unfold IsConvexMeasureLtPred4
  split_ifs
  exacts [h, CoreArithmeticNs2898.integrable_eq_zero_lem]

omit [Fact p.Prime] in
private theorem convex_measure_lt_lem_56 (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (IsConvexMeasureLtPred4 γ j i μ * IsConvexMeasureLtPred4 γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [IsConvexMeasureLtPred4, lt_min_iff]
  split_ifs <;> simp_all

variable {D : ConvexMeasureNs90 W} [W.IsDense] {E : towerBound → ZMod (p ^ n)}

theorem core_arithmetic_eq_lem_9036 (hp : 7 ≤ p) (hE : MatrixLinearNs1134 E) {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ')
    (hj : j ≤ n) :
    tensorLiouvilleDef_126 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (IsConvexMeasureLtPred4 γ j i μ * IsConvexMeasureLtPred4 γ' j' i μ : ℝ) ∂zmodDef_38 p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [convex_measure_lt_lem_56, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (sum_integral_mem_of_zmod_lem_6 (zmod_le_lem_18 h j) (zmod_le_lem_18 h' j') 1 hE).2.2, D.convex_measure_eq_lem_2316 (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => primeIntegralPrimeDef p γ γ') fun i hi => by
      simp only [convex_measure_lt_lem_56, Finset.mem_range.1 hi, ↓reduceIte, primeIntegralPrimeDef],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem convex_measure_exists_lem_304 (D : ConvexMeasureNs90 W) (hE : MatrixLinearNs1134 E) :
    ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W n E) h_step_hyp_16826 ∧ ∀ y ∈ CoreArithmeticNs2898.IsAbsZmodExistsPred D E, FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W n E) h_step_hyp_16826 y := by
  obtain ⟨B, hB⟩ := hE.matrix_linear_eq_lem_10900
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  exact ⟨_, matrix_linear_eq_lem_3368, fun _ ⟨γ, hγ, e⟩ => e ▸ polynomial_rings_prop_lem_2038 γ hγ⟩

omit [W.IsDense] in
theorem core_arithmetic_mem_of_matrix_lem_40 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (j : ℕ) : low D n γ j E ∈ CoreArithmeticNs2898.IsAbsZmodExistsPred D E :=
  ⟨IsConvexMeasureLtPred4 γ j, zmod_le_lem_18 h j, rfl⟩

section One
variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l)
include h
theorem convex_measure_le_lem_2632 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) ((L.G j).up n E) (low D n (convexMeasureDef_566 η l) j E) :=
  ((L.good j).zmod_lt_lem_36 h hj).2.2.2.2.2 E hE

theorem convex_measure_le_lem_1336 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem ((L.G j).up n E) ^ 2 = j * absDef_16 η :=
  (L.good j).finrank_abs_zmod_eq_lem h (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)

theorem convex_measure_le_lem_158 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {u : W.M.F} (hu : ConvexMeasureConeNs2 E u) :
    0 ≤ tensorLiouvilleDef_126 ((L.G j).up n E) u :=
  convex_measure_le_lem_1746 ((L.good j).zmod_lt_lem_36 h hj).1 ((L.good j).zmod_lt_lem_36 h hj).2.1 hE (hu.convex_measure_eq_lem_7594 hE.1)

theorem convex_measure_le_lem_2112 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {y : ConvexMeasureNs1340 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * absDef_16 η ≤ tensorLiouvilleDef_126 ((L.G j).up n E) (y E) := by
  obtain ⟨convex_measure_eq_lem_1910, -, abs_eq_lem_1510, -⟩ := (L.good j).zmod_lt_lem_36 h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, convex_measure_le_lem_1336 h L hj hE] using
    convex_measure_le_lem_2224 (δ := 0) convex_measure_eq_lem_1910 (ϱ := 1) (by simpa only [one_smul] using abs_eq_lem_1510) hE.1
      (f := id) hE (hy.polynomial_rings_exists_lem hE) ((convex_measure_iff_lem_148.1 (val_iff_lem.1 le)) E hE)

theorem zmod_prop_lem_58 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (CoreArithmeticNs2898.zmod_iff_lem_88.2 (WittSubspaceNs138.core_arithmetic_le_lem_6642 h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' h_exp_le_hyp_114 => ?_
    simpa using ConvexMeasureNs1282.convex_measure_eq_lem_1906 h (L.good j') hj hG' h_exp_le_hyp_114

end One

section Two
variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (L : WittSubspaceNs138 D η l)
  (L' : WittSubspaceNs138 D η' l')
include h h'
theorem convex_measure_le_lem_1354 (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') := by
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := convex_measure_exists_lem_304 D hE
  rw [← core_arithmetic_eq_lem_9036 (D := D) h.val_fld_5902 hE (convex_measure_eq_lem_6614 η l) (convex_measure_eq_lem_6614 η' l') hj]
  exact (convex_measure_le_lem_3902 matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 _ (core_arithmetic_mem_of_matrix_lem_40 (convex_measure_eq_lem_6614 η l) j))
    (polynomial_rings_prop_lem_2038 _ (core_arithmetic_mem_of_matrix_lem_40 (convex_measure_eq_lem_6614 η' l') j')) (convex_measure_le_lem_2632 h L hj hE) (convex_measure_le_lem_2632 h' L' hj' hE)).1

theorem convex_measure_le_lem_2386 (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    j * absDef_16 η' ≤ tensorLiouvilleDef_126 ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').zmod_lt_lem_36 h hj'
  refine convex_measure_le_lem_2112 h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').zmod_lt_lem_36 h' hj').1 r.1.eqv
    (WittSubspaceNs138.core_arithmetic_le_lem_6642 h' L' hj hj') (ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hj' (PlacedTensorLiouville.MatrixLinearNs1650.log_le_lem_14 h h' sub L L' j')))
  exact ((L'.good j).zmod_lt_lem_36 h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem convex_measure_le_lem_4258 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.val_fld_1200, h.sum_le_lem_8]

omit [Fact p.Prime] in
theorem convex_measure_le_lem_3360 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : lo η l < polynomial_rings_prop_lem_12 η l := by
  rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sum_le_lem_8]

omit [Fact p.Prime] in
theorem matrix_linear_exists_lem_10 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : 5 * polynomial_rings_prop_lem_12 η l < 6 * lo η l := by
  rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_1200, h.sum_le_lem_8]

omit [Fact p.Prime] in
theorem log_ne_zero_lem_8 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : absDef_16 η = Real.log (polynomial_rings_prop_lem_12 η l) - Real.log (lo η l) := by
  rw [← Real.log_div (convex_measure_le_lem_4258 h |>.trans (convex_measure_le_lem_3360 h)).ne' (convex_measure_le_lem_4258 h).ne', absDef_16, polynomial_rings_prop_lem_12, lo,
    mul_div_mul_left _ _ (by linarith [h.sum_le_lem_8] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_2420 (η l η' l' μ : ℝ) : (convexMeasureDef_566 η l μ * convexMeasureDef_566 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l'))).indicator 1 μ := by
  simp only [convexMeasureDef_566, coreArithmeticDef_804, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem convex_measure_eq_zero_lem_388 (h : min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l') ≤ max (lo η l) (lo η' l')) :
    primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') = 0 := by
  simp only [primeIntegralPrimeDef, convex_measure_eq_lem_2420, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem convex_measure_eq_lem_542 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : polynomial_rings_prop_lem_12 η'' l'' = min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l')) : primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') = absDef_16 η'' := by
  rw [primeIntegralPrimeDef, ← h.integral_eq_lem_82.1]
  congr 1
  funext μ
  rw [convex_measure_eq_lem_2420, ← a, ← b]
  simp only [convexMeasureDef_566, coreArithmeticDef_804, Set.indicator_apply]
  split_ifs <;> simp

theorem convex_measure_eq_lem_414 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l')
    (h'' : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l')
    (L'' : WittSubspaceNs138 D η'' l'') (a : lo η' l' = lo η l) (b : polynomial_rings_prop_lem_12 η' l' = lo η'' l'')
    (c : polynomial_rings_prop_lem_12 η'' l'' = polynomial_rings_prop_lem_12 η l) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    convex_measure_le_lem_2386 h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [convex_measure_le_lem_3360 h''])) le_rfl hj hE
  have s'' :=
    convex_measure_le_lem_2386 h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [convex_measure_le_lem_3360 h']) c.le) le_rfl hj hE
  have x := convex_measure_le_lem_1354 h' h'' L' L'' hj hj hE
  rw [convex_measure_eq_zero_lem_388 (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * absDef_16 η = j * absDef_16 η' + j * absDef_16 η'' := by
    rw [log_ne_zero_lem_8 h, log_ne_zero_lem_8 h', log_ne_zero_lem_8 h'', a, b, c]; ring
  have d := abs_le_lem_16 ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_1336 h L hj hE, convex_measure_le_lem_1336 h' L' hj hE, convex_measure_le_lem_1336 h'' L'' hj hE] at d
  have artin_galois_eq_lem_2998 := convex_measure_le_lem_3684 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [convex_measure_eq_lem_500 _ ((L'.G j).up n E), convex_measure_eq_lem_500 _ ((L''.G j).up n E)] at artin_galois_eq_lem_2998
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem card_exists_lem_108 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ polynomial_rings_prop_lem_12 η l) :
    ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = a ∧ polynomial_rings_prop_lem_12 η' l' = b ∧ Nonempty (WittSubspaceNs138 D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (convex_measure_le_lem_3360 h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    convex_measure_exists_lem_128 h.val_fld_5902 (by linarith) hab (by linarith) (by linarith [matrix_linear_exists_lem_10 h])
  exact ⟨η', l', h', e, e', tensor_liouville_exists_lem_56 h'⟩

def Below (L' : WittSubspaceNs138 D η' l') (L : WittSubspaceNs138 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : towerBound → ZMod (p ^ n)⦄, MatrixLinearNs1134 E → ∀ ⦃u : W.M.F⦄, ConvexMeasureConeNs2 E u →
    tensorLiouvilleDef_126 u ((L'.G j).up n E) ≤ tensorLiouvilleDef_126 u ((L.G j).up n E)

theorem convex_measure_prop_lem_806 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l')
    (h'' : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l')
    (L'' : WittSubspaceNs138 D η'' l'') (a : lo η' l' = lo η l) (b : polynomial_rings_prop_lem_12 η' l' = lo η'' l'')
    (c : polynomial_rings_prop_lem_12 η'' l'' = polynomial_rings_prop_lem_12 η l) : Below L' L ∧ Below L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [convex_measure_eq_lem_414 h h' h'' L L' L'' a b c hj hE] <;>
    linarith [convex_measure_le_lem_3684 u ((L'.G j).up n E) ((L''.G j).up n E), convex_measure_le_lem_158 h'' L'' hj hE hu,
      convex_measure_le_lem_158 h' L' hj hE hu, convex_measure_eq_lem_500 u ((L''.G j).up n E), convex_measure_eq_lem_500 u ((L'.G j).up n E)]

theorem diff_eventually_of_finrank_inj_lem (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < polynomial_rings_prop_lem_12 η l) :
    ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = a ∧ polynomial_rings_prop_lem_12 η' l' = polynomial_rings_prop_lem_12 η l ∧
      ∃ L' : WittSubspaceNs138 D η' l', Below L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := card_exists_lem_108 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := card_exists_lem_108 D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (convex_measure_prop_lem_806 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem complex_analytic_eq_of_inj_lem_6 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ polynomial_rings_prop_lem_12 η l) :
    ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = lo η l ∧ polynomial_rings_prop_lem_12 η' l' = b ∧
      ∃ L' : WittSubspaceNs138 D η' l', Below L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := card_exists_lem_108 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := card_exists_lem_108 D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (convex_measure_prop_lem_806 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem convex_measure_le_lem_430 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p)
    (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    j * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') ≤ tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').zmod_lt_lem_36 h' hj').1.eqv.polynomial_rings_exists_lem hE
  by_cases hd : min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l') ≤ max (lo η l) (lo η' l')
  · rw [convex_measure_eq_zero_lem_388 hd, mul_zero]
    exact convex_measure_le_lem_158 h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    diff_eventually_of_finrank_inj_lem h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : coreArithmeticDef_804 η₁ l₁ ⊆ coreArithmeticDef_804 η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    complex_analytic_eq_of_inj_lem_6 h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := convex_measure_le_lem_2386 h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [convex_measure_eq_lem_542 h₂ (e₂.trans e₁) f₂, convex_measure_eq_lem_500]
  exact (s.trans_eq (convex_measure_eq_lem_500 _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_398 (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by
  simp only [primeIntegralPrimeDef, mul_comm]

theorem convex_measure_eq_lem_6526 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p)
    (hI' : coreArithmeticDef_804 η' l' ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') := by
  refine le_antisymm (convex_measure_le_lem_1354 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with h_step_hyp_38906 | h_step_hyp_38906
  · rw [min_eq_left h_step_hyp_38906]
    exact convex_measure_le_lem_430 h h' hI L L' h_step_hyp_38906 hj' hE
  · rw [min_eq_right h_step_hyp_38906, convex_measure_eq_lem_500, convex_measure_eq_zero_lem_398]
    exact convex_measure_le_lem_430 h' h hI' L' L h_step_hyp_38906 hj hE

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
