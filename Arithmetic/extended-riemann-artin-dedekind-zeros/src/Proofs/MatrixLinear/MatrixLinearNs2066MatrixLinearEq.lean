module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs1608PolynomialRingsEq
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2066

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem matrix_linear_eq_lem_1652 (v : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 v (m + 1) = coreArithmeticDef_62 v := by
  unfold mvpolyPolyDef_42
  simp

theorem submodule_le_lem_56 (v : IsSubmoduleIffPred42 p m) : mvpolyPolyDef_42 v 0 = ⊥ := by
  unfold mvpolyPolyDef_42
  have h : ((p : ZMod (p ^ (m + 1)))) ^ (m + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simp [h]

theorem matrix_linear_lt_lem_90 (l : ℕ) : MatrixLinearNs30 (1 : MatrixLinearNs806 p m) (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then m + 1 else 0, fun i => by dsimp only; split_ifs <;> omega, Or.inl ?_⟩
  unfold prod_eq_lem_8
  apply le_antisymm
  · refine le_iSup_of_le ⟨l, by omega⟩ ?_
    simp [matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652]
  · refine iSup_le fun i => ?_
    by_cases h : (i : ℕ) = l
    · simp [h, matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652]
    · simp [h, submodule_le_lem_56]

theorem submodule_ne_lem_8 (l : ℕ) : MatrixLinearNs30 (1 : MatrixLinearNs806 p m) (hyp 1 l) := by
  refine ⟨l + 1, fun i => if (i : ℕ) = l then 0 else m + 1, fun i => by dsimp only; split_ifs <;> omega,
    Or.inr ?_⟩
  unfold prod_eq_lem_8 log_eventually_lem_8 hyp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have artin_galois_eq_lem_4524 : i ≠ l := hi
    rcases lt_or_gt_of_ne artin_galois_eq_lem_4524 with h | h
    · refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨i, by omega⟩ ?_)
      simp [artin_galois_eq_lem_4524, matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652, Submodule.mem_span_singleton_self]
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Set.mem_Ici.2 h, rfl⟩)
  · refine sup_le (iSup_le fun i => ?_) (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    · by_cases h : (i : ℕ) = l
      · simp [h, submodule_le_lem_56]
      · simp only [h, if_false, matrix_linear_ne_zero_lem_858, matrix_linear_eq_lem_1652]
        exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨i, h, matrix_linear_ne_zero_lem_858 i⟩)
    · simp only [Set.mem_Ici] at hi
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega

theorem matrix_linear_eq_lem_9126 (k : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 k).deriv_norm_integral_le_lem_2 = X.C.core_arithmetic_eq_of_matrix_lem_476 (-((X.matrix_linear_eq_lem_7132 k).mem.toLp (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k))) := rfl

theorem matrix_linear_eq_lem_13558 (l n : ℕ) :
    (X.core_arithmetic_le_lem_114 (Finsupp.single l (n : ℤ))).deriv_norm_integral_le_lem_2 = (n : ℝ≥0) • X.ζ (hyp 1 l) := by
  have matrixLinearDef_1242 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single l 1) := by
    funext x
    unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
    simp [Finsupp.sum_single_index]
  rw [matrix_linear_eq_lem_9126, MemLp.toLp_congr _ ((X.matrix_linear_eq_lem_7132 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun matrixLinearDef_1242 x),
    MemLp.toLp_const_smul _ (X.matrix_linear_eq_lem_7132 (Finsupp.single l 1)).mem, ← smul_neg, X.C.convex_measure_eq_lem_2470, ← matrix_linear_eq_lem_9126,
    show X.core_arithmetic_le_lem_114 (Finsupp.single l 1) = X.matrixLinearDef_216 l from rfl, X.matrix_linear_mem_lem_578]

theorem abs_eq_lem_398 (s : Finset ℕ) (c : ℕ → ℝ≥0) (N : ℕ → CoreArithmeticNs3798 p m) (hN : ∀ l, MatrixLinearNs30 (1 : MatrixLinearNs806 p m) (N l)) :
    Cone (X.ζ '' {N | MatrixLinearNs30 (1 : MatrixLinearNs806 p m) N}) (core_arithmetic_prop_lem_1546 s fun l => c l • X.ζ (N l)) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => exact Cone.zero
  | cons l L ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Cone.box (Cone.smul _ (Cone.gen ⟨N l, hN l, rfl⟩)) ih

theorem abs_eq_lem_558 (k : ℕ →₀ ℤ) : Cone (X.ζ '' {N | MatrixLinearNs30 (1 : MatrixLinearNs806 p m) N}) (X.core_arithmetic_le_lem_114 k).up := by
  induction k using Finsupp.induction with
  | zero =>
    rw [ConvexMeasureNs1608.supp_eq_lem_8 X (k := 0) (fun l => le_refl _)]
    exact abs_eq_lem_398 X _ _ _ fun l => matrix_linear_lt_lem_90 l
  | single_add a b f _ _ ih =>
    rw [ConvexMeasureNs1608.convex_measure_eq_zero_lem_582]
    refine Cone.box ?_ ih
    rcases le_or_gt 0 b with hb | hb
    · rw [ConvexMeasureNs1608.supp_eq_lem_8 X (k := Finsupp.single a b) fun l => by
        by_cases h : a = l <;> simp [Finsupp.single_apply, h, hb]]
      exact abs_eq_lem_398 X _ _ _ fun l => matrix_linear_lt_lem_90 l
    · have hs : Finsupp.single a b = -Finsupp.single a (((-b).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega), Finsupp.single_neg, neg_neg]
      rw [hs, X.matrix_linear_eq_lem_6400]
      show Cone _ (X.core_arithmetic_le_lem_114 (Finsupp.single a (((-b).toNat : ℕ) : ℤ))).deriv_norm_integral_le_lem_2
      rw [matrix_linear_eq_lem_13558]
      exact Cone.smul _ (Cone.gen ⟨hyp 1 a, submodule_ne_lem_8 a, rfl⟩)

def matrixLinearDef_1450 (k : ℕ →₀ ℤ) : Lp ℝ 2 X.C.ν := (X.matrix_linear_eq_lem_7132 k).mem.toLp (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k)

theorem polynomial_rings_eq_lem_3152 (k k' : ℕ →₀ ℤ) : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (k + k') = PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k + PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 k' := by
  funext x
  unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem matrix_linear_eq_lem_7744 (k k' : ℕ →₀ ℤ) : matrixLinearDef_1450 X (k + k') = matrixLinearDef_1450 X k + matrixLinearDef_1450 X k' := by
  unfold matrixLinearDef_1450
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (polynomial_rings_eq_lem_3152 k k') x)

theorem matrix_linear_eq_lem_6738 (a : ℕ) (b : ℤ) : matrixLinearDef_1450 X (Finsupp.single a b) = (b : ℝ) • matrixLinearDef_1450 X (Finsupp.single a 1) := by
  have matrixLinearDef_1242 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single a b) = (b : ℝ) • PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16 (Finsupp.single a 1) := by
    funext x
    unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_prop_of_mvpoly_poly_lem_16
    simp [Finsupp.sum_single_index]
  unfold matrixLinearDef_1450
  rw [MemLp.toLp_congr _ ((X.matrix_linear_eq_lem_7132 (Finsupp.single a 1)).mem.const_smul (b : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun matrixLinearDef_1242 x), MemLp.toLp_const_smul]

theorem submodule_eq_lem_382 {a l : ℕ} (matrix_linear_ne_zero_lem_686 : a ≠ l) : coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 l) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨h1, h2⟩
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h2
  have h := congrArg (fun v : IsSubmoduleIffPred42 p m => v a) hd
  simp [Finsupp.single_apply, Ne.symm matrix_linear_ne_zero_lem_686] at h
  simp [← h]

theorem matrix_linear_lt_lem_392 (l : ℕ) : 0 < logDef_34 (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ⊥ := by
  rw [← matrix_linear_eq_lem_1652, matrix_linear_eq_lem_8304 (zmod_eq_lem_702 (l := l) (by simp)) le_rfl]
  positivity

theorem matrix_linear_eq_lem_500 (a l : ℕ) :
    inner ℝ (matrixLinearDef_1450 X (Finsupp.single a 1)) (matrixLinearDef_1450 X (Finsupp.single l 1)) =
      κ * logDef_34 (coreArithmeticDef_62 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) ⊓ coreArithmeticDef_62 (convexMeasureDef_40 l)) ⊥ := by
  rw [← X.C.convex_measure_eq_lem_5704]
  show tensorLiouvilleDef_126 (X.matrixLinearDef_216 a).up (X.matrixLinearDef_216 l).up = _
  rw [X.matrix_linear_eq_lem_11110, X.matrix_linear_eq_lem_11110]
  exact X.witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_856 _ _ (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _)

theorem matrix_linear_eq_lem_10304 (k : ℕ →₀ ℤ) (l : ℕ) :
    inner ℝ (matrixLinearDef_1450 X k) (matrixLinearDef_1450 X (Finsupp.single l 1)) = (k l : ℝ) * (κ * logDef_34 (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ⊥) := by
  induction k using Finsupp.induction with
  | zero =>
    have h0 : matrixLinearDef_1450 X 0 = 0 := by
      have h := matrix_linear_eq_lem_7744 X 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    simp [h0]
  | single_add a b f _ _ ih =>
    rw [matrix_linear_eq_lem_7744, inner_add_left, matrix_linear_eq_lem_6738, real_inner_smul_left, matrix_linear_eq_lem_500, ih]
    by_cases matrix_linear_ne_zero_lem_686 : a = l
    · subst matrix_linear_ne_zero_lem_686
      simp only [inf_idem, Finsupp.add_apply, Finsupp.single_eq_same]
      push_cast
      ring
    · rw [submodule_eq_lem_382 matrix_linear_ne_zero_lem_686, Finsupp.add_apply, Finsupp.single_apply, if_neg matrix_linear_ne_zero_lem_686]
      have hr : logDef_34 (⊥ : CoreArithmeticNs3798 p m) ⊥ = 0 := by
        unfold logDef_34
        simp
      rw [hr]
      push_cast
      ring

theorem convex_measure_eq_zero_lem_432 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.core_arithmetic_le_lem_114 k).up.schemes_curves_eq_lem_2 {a} = 0 := by
  have hN : PolynomialRingsNs74 (X.core_arithmetic_le_lem_114 k).up := X.witt_subspace_eq_of_mvpoly_poly_lem_350.normal 1 _ (abs_eq_lem_558 X k)
  have coeff_ne_zero_of_val_lem : (norm_integral_eq_of_measurable_lem (X.core_arithmetic_le_lem_114 k).up ^ 2).toNNReal ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ : ∃ l, k l ≠ 0 := by
      by_contra core_arithmetic_eq_lem_7230
      push_neg at core_arithmetic_eq_lem_7230
      exact hk (Finsupp.ext core_arithmetic_eq_lem_7230)
    have h1 : norm_integral_eq_of_measurable_lem (X.core_arithmetic_le_lem_114 k).up ^ 2 = 0 := le_antisymm (Real.toNNReal_eq_zero.1 h0) (sq_nonneg _)
    have hF : matrixLinearDef_1450 X k = 0 := by
      have h2 : inner ℝ (matrixLinearDef_1450 X k) (matrixLinearDef_1450 X k) = 0 := by
        rw [← X.C.convex_measure_eq_lem_5704]
        show tensorLiouvilleDef_126 (X.core_arithmetic_le_lem_114 k).up (X.core_arithmetic_le_lem_114 k).up = 0
        rw [convex_measure_eq_zero_lem_266, h1]
      exact inner_self_eq_zero.1 h2
    have h3 := matrix_linear_eq_lem_10304 X k l
    rw [hF, inner_zero_left] at h3
    have hr := matrix_linear_lt_lem_392 (p := p) (m := m) l
    have artin_galois_exists_lem_838 : (k l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact mul_ne_zero artin_galois_exists_lem_838 (by positivity) h3.symm
  rw [show (X.core_arithmetic_le_lem_114 k).up.schemes_curves_eq_lem_2 = _ from hN]
  exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 coeff_ne_zero_of_val_lem Real.volume_singleton

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs2066
