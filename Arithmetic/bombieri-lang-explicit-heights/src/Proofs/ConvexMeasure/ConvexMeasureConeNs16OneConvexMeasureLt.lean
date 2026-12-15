module
public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2898ComputableEq18
import Proofs.ConvexMeasure.MatrixLinearNs1650LogLe14
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import all Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def IsConvexMeasureLtPred4 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : ConvexMeasureNs90 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : ConvexMeasureNs1340 W n := convexMeasureDef_818 D n (IsConvexMeasureLtPred4 γ j)

theorem zmod_le_lem_18 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureLtPred4 γ j i) := by
  unfold IsConvexMeasureLtPred4
  split_ifs
  exacts [h, CoreArithmeticNs2898.integrable_eq_zero_lem]

variable {D : ConvexMeasureNs90 W} [W.IsDense] {E : towerBound → ZMod (p ^ n)}

theorem core_arithmetic_eq_lem_9036 (hp : 7 ≤ p) (hE : MatrixLinearNs1134 E) {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') (hj : j ≤ n) :
    tensorLiouvilleDef_126 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  rw [low, low, (sum_integral_mem_of_zmod_lem_6 (zmod_le_lem_18 h j) (zmod_le_lem_18 h' j') 1 hE).2.2, D.convex_measure_eq_lem_2316 (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => primeIntegralPrimeDef p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [IsConvexMeasureLtPred4, h₁, h₂, ite_true, primeIntegralPrimeDef]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [IsConvexMeasureLtPred4, h₁.not_gt]

theorem convex_measure_exists_lem_304 (D : ConvexMeasureNs90 W) (hE : MatrixLinearNs1134 E) :
    ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W n E) h_step_hyp_16826 ∧ ∀ y ∈ CoreArithmeticNs2898.IsAbsZmodExistsPred D E, FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W n E) h_step_hyp_16826 y := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨_, matrix_linear_eq_lem_3368, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact polynomial_rings_prop_lem_2038 γ hγ

omit [W.IsDense] in
theorem core_arithmetic_mem_of_matrix_lem_40 {γ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (j : ℕ) : low D n γ j E ∈ CoreArithmeticNs2898.IsAbsZmodExistsPred D E :=
  ⟨_, zmod_le_lem_18 h j, rfl⟩

section One
variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l)
include h
theorem convex_measure_le_lem_2632 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) ((L.G j).up n E) (low D n (convexMeasureDef_566 η l) j E) :=
  ((L.good j).zmod_lt_lem_36 h hj).2.2.2.2.2 E hE
theorem convex_measure_le_lem_1336 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem ((L.G j).up n E) ^ 2 = j * absDef_16 η :=
  (L.good j).finrank_abs_zmod_eq_lem h (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)
theorem convex_measure_le_lem_158 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {u : W.M.F} (hu : ConvexMeasureConeNs2 E u) : 0 ≤ tensorLiouvilleDef_126 ((L.G j).up n E) u :=
  convex_measure_le_lem_1746 ((L.good j).zmod_lt_lem_36 h hj).1 ((L.good j).zmod_lt_lem_36 h hj).2.1 hE (hu.convex_measure_eq_lem_7594 hE.1)
theorem convex_measure_le_lem_2112 (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {y : ConvexMeasureNs1340 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * absDef_16 η ≤ tensorLiouvilleDef_126 ((L.G j).up n E) (y E) := by
  obtain ⟨convex_measure_eq_lem_1910, -, complex_analytic_le_lem_14, -⟩ := (L.good j).zmod_lt_lem_36 h hj
  have := convex_measure_le_lem_2224 (ϱ := 1) convex_measure_eq_lem_1910 (by simpa only [one_smul] using complex_analytic_le_lem_14) hE.1 (f := id) hE (hy.polynomial_rings_exists_lem hE)
    (convex_measure_iff_lem_148.1 (val_iff_lem.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, convex_measure_le_lem_1336 h L hj hE] at this
theorem zmod_prop_lem_58 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (CoreArithmeticNs2898.zmod_iff_lem_88.2 (L.core_arithmetic_le_lem_6642 h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using ConvexMeasureNs1282.convex_measure_eq_lem_1906 h (L.good j') hj hG' hE
end One

section Two
variable (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l')
include h h'
theorem convex_measure_le_lem_1354 (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') := by
  obtain ⟨h_step_hyp_16826, matrix_linear_eq_lem_3368, polynomial_rings_prop_lem_2038⟩ := convex_measure_exists_lem_304 D hE
  rw [← core_arithmetic_eq_lem_9036 (D := D) h.val_fld_5902 hE (convex_measure_eq_lem_6614 η l) (convex_measure_eq_lem_6614 η' l') hj]
  exact (convex_measure_le_lem_3902 matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 _ (core_arithmetic_mem_of_matrix_lem_40 (convex_measure_eq_lem_6614 η l) j)) (polynomial_rings_prop_lem_2038 _ (core_arithmetic_mem_of_matrix_lem_40 (convex_measure_eq_lem_6614 η' l') j'))
    (convex_measure_le_lem_2632 h L hj hE) (convex_measure_le_lem_2632 h' L' hj' hE)).1
theorem convex_measure_le_lem_2386 (sub : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    j * absDef_16 η' ≤ tensorLiouvilleDef_126 ((L'.G j).up n E) ((L.G j').up n E) := by
  have convex_measure_eq_lem_1910 := fun i (hi : i ≤ n) => ConvexMeasureNs1282.convex_measure_le_lem_4338 hi (L'.good i).convex_measure_eq_lem_1910
  have top := (ConvexMeasureNs1282.convex_measure_le_lem_4338 hj' (L.good j').convex_measure_eq_lem_1910).eqv
  exact convex_measure_le_lem_2112 h' L' (hj.trans hj') hE top (Le.trans (convex_measure_eq_lem_1910 j (hj.trans hj')).eqv (convex_measure_eq_lem_1910 j' hj') top
    (L'.core_arithmetic_le_lem_6642 h' hj hj') (ConvexMeasureNs1282.core_arithmetic_le_lem_6642 hj' (log_le_lem_14 h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem convex_measure_le_lem_4258 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : 0 < lo η l := mul_pos (by linarith [h.sqrtNormIntegralDef]) (by linarith [h.val_fld_1200])
omit [Fact p.Prime] in
theorem convex_measure_le_lem_3360 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : lo η l < polynomial_rings_prop_lem_12 η l := by rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_3528, h.sqrtNormIntegralDef]
omit [Fact p.Prime] in
theorem matrix_linear_exists_lem_10 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : 5 * polynomial_rings_prop_lem_12 η l < 6 * lo η l := by rw [lo, polynomial_rings_prop_lem_12]; nlinarith [h.val_fld_1200, h.sqrtNormIntegralDef]
omit [Fact p.Prime] in
theorem log_ne_zero_lem_8 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) : absDef_16 η = Real.log (polynomial_rings_prop_lem_12 η l) - Real.log (lo η l) := by
  have convexMeasureDef_642 : l ≠ 0 := ne_of_gt (by linarith [h.sqrtNormIntegralDef])
  rw [← Real.log_div ((convex_measure_le_lem_4258 h).trans (convex_measure_le_lem_3360 h)).ne' (convex_measure_le_lem_4258 h).ne', lo, polynomial_rings_prop_lem_12, mul_div_mul_left _ _ convexMeasureDef_642, absDef_16]

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_2420 (η l η' l' μ : ℝ) : (convexMeasureDef_566 η l μ * convexMeasureDef_566 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ coreArithmeticDef_804 η l <;> by_cases b : μ ∈ coreArithmeticDef_804 η' l' <;> simp [convexMeasureDef_566, a, b, ← coreArithmeticDef_804.eq_1]
theorem convex_measure_eq_zero_lem_388 (h : min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l') ≤ max (lo η l) (lo η' l')) :
    primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') = 0 := by
  simp [primeIntegralPrimeDef, convex_measure_eq_lem_2420, Set.Ioo_eq_empty h.not_gt]
theorem convex_measure_eq_lem_542 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : polynomial_rings_prop_lem_12 η'' l'' = min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l')) : primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') = absDef_16 η'' := by
  rw [← h.integral_eq_lem_82.1, primeIntegralPrimeDef]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [convex_measure_eq_lem_2420, ← a, ← b]
  by_cases c : μ ∈ coreArithmeticDef_804 η'' l'' <;> simp [convexMeasureDef_566, c, ← coreArithmeticDef_804.eq_1]

theorem convex_measure_eq_lem_414 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (h'' : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (L : WittSubspaceNs138 D η l)
    (L' : WittSubspaceNs138 D η' l') (L'' : WittSubspaceNs138 D η'' l'') (a : lo η' l' = lo η l) (b : polynomial_rings_prop_lem_12 η' l' = lo η'' l'')
    (c : polynomial_rings_prop_lem_12 η'' l'' = polynomial_rings_prop_lem_12 η l) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : coreArithmeticDef_804 η' l' ⊆ coreArithmeticDef_804 η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (convex_measure_le_lem_3360 h'').le)
  have h_subset_hyp_8 : coreArithmeticDef_804 η'' l'' ⊆ coreArithmeticDef_804 η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (convex_measure_le_lem_3360 h').le) c.le
  have h₁ := convex_measure_le_lem_2386 h h' L L' sub' le_rfl hj hE
  have h₂ := convex_measure_le_lem_2386 h h'' L L'' h_subset_hyp_8 le_rfl hj hE
  have h₃ := convex_measure_le_lem_1354 h' h'' L' L'' hj hj hE
  rw [convex_measure_eq_zero_lem_388 ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := convex_measure_le_lem_3684 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : absDef_16 η = absDef_16 η' + absDef_16 η'' := by rw [log_ne_zero_lem_8 h, log_ne_zero_lem_8 h', log_ne_zero_lem_8 h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_le_lem_1336 h L hj hE, convex_measure_le_lem_1336 h' L' hj hE, convex_measure_le_lem_1336 h'' L'' hj hE, add]
  rw [convex_measure_eq_lem_500] at h₁ h₂
  linarith

variable (D) in
theorem card_exists_lem_108 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ polynomial_rings_prop_lem_12 η l) : ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = a ∧ polynomial_rings_prop_lem_12 η' l' = b ∧ Nonempty (WittSubspaceNs138 D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (convex_measure_le_lem_3360 h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := convex_measure_exists_lem_128 h.val_fld_5902 (h₁.trans ha) hab (hb.trans h₂) (by linarith [matrix_linear_exists_lem_10 h])
  exact ⟨η', l', h', e₁, e₂, tensor_liouville_exists_lem_56 h'⟩

def Below (L' : WittSubspaceNs138 D η' l') (L : WittSubspaceNs138 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : towerBound → ZMod (p ^ n)⦄, MatrixLinearNs1134 E → ∀ ⦃u : W.M.F⦄, ConvexMeasureConeNs2 E u →
    tensorLiouvilleDef_126 u ((L'.G j).up n E) ≤ tensorLiouvilleDef_126 u ((L.G j).up n E)

theorem convex_measure_prop_lem_806 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (h'' : MatrixLinearNs370.ConvexMeasureNs1122 p η'' l'') (L : WittSubspaceNs138 D η l)
    (L' : WittSubspaceNs138 D η' l') (L'' : WittSubspaceNs138 D η'' l'') (a : lo η' l' = lo η l) (b : polynomial_rings_prop_lem_12 η' l' = lo η'' l'')
    (c : polynomial_rings_prop_lem_12 η'' l'' = polynomial_rings_prop_lem_12 η l) : Below L' L ∧ Below L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [convex_measure_eq_lem_414 h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  · exact le_add_of_nonneg_right (convex_measure_eq_lem_500 u _ ▸ convex_measure_le_lem_158 h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (convex_measure_eq_lem_500 u _ ▸ convex_measure_le_lem_158 h' L' hj hE hu)

theorem diff_eventually_of_finrank_inj_lem (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < polynomial_rings_prop_lem_12 η l) :
    ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = a ∧ polynomial_rings_prop_lem_12 η' l' = polynomial_rings_prop_lem_12 η l ∧ ∃ L' : WittSubspaceNs138 D η' l', Below L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := card_exists_lem_108 D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := card_exists_lem_108 D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (convex_measure_prop_lem_806 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem complex_analytic_eq_of_inj_lem_6 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ polynomial_rings_prop_lem_12 η l) :
    ∃ η' l', MatrixLinearNs370.ConvexMeasureNs1122 p η' l' ∧ lo η' l' = lo η l ∧ polynomial_rings_prop_lem_12 η' l' = b ∧ ∃ L' : WittSubspaceNs138 D η' l', Below L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := card_exists_lem_108 D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := card_exists_lem_108 D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (convex_measure_prop_lem_806 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem convex_measure_le_lem_430 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l)
    (L' : WittSubspaceNs138 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    j * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') ≤ tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (ConvexMeasureNs1282.convex_measure_le_lem_4338 hj' (L'.good j').convex_measure_eq_lem_1910).eqv.polynomial_rings_exists_lem hE
  rcases le_or_gt (min (polynomial_rings_prop_lem_12 η l) (polynomial_rings_prop_lem_12 η' l')) (max (lo η l) (lo η' l')) with norm_exists_of_closed_lem | lt
  · rw [convex_measure_eq_zero_lem_388 norm_exists_of_closed_lem, mul_zero]
    exact convex_measure_le_lem_158 h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, h_step_hyp_61958⟩ := diff_eventually_of_finrank_inj_lem h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : coreArithmeticDef_804 η₁ l₁ ⊆ matrix_linear_eq_lem_80 p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, h_step_hyp_28168⟩ := complex_analytic_eq_of_inj_lem_6 h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : coreArithmeticDef_804 η₂ l₂ ⊆ coreArithmeticDef_804 η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [convex_measure_eq_lem_542 h₂ (a₂.trans a₁) b₂, convex_measure_eq_lem_500]
  exact ((convex_measure_le_lem_2386 h' h₂ L' L₂ sub hj hj' hE).trans_eq (convex_measure_eq_lem_500 _ _)).trans
    ((h_step_hyp_28168 (hj.trans hj') hE fix).trans (h_step_hyp_61958 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_398 (γ γ' : ℝ → ℝ≥0) : primeIntegralPrimeDef p γ γ' = primeIntegralPrimeDef p γ' γ := by simp only [primeIntegralPrimeDef, mul_comm]

theorem convex_measure_eq_lem_6526 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') (hI : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (hI' : coreArithmeticDef_804 η' l' ⊆ matrix_linear_eq_lem_80 p)
    (L : WittSubspaceNs138 D η l) (L' : WittSubspaceNs138 D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * primeIntegralPrimeDef p (convexMeasureDef_566 η l) (convexMeasureDef_566 η' l') := by
  refine le_antisymm (convex_measure_le_lem_1354 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact convex_measure_le_lem_430 h h' hI L L' le hj' hE
  · rw [min_eq_right le, convex_measure_eq_zero_lem_398, convex_measure_eq_lem_500]
    exact convex_measure_le_lem_430 h' h hI' L' L le hj hE

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureConeNs16
