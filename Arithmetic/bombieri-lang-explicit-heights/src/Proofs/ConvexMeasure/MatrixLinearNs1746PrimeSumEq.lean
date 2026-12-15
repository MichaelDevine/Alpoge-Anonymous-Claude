module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem prime_sum_eq_lem (p : ℕ) (ω : ι → ℝ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    WittSubspaceNs1048.matrixLinearDef_1512 p ω a = ∑ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WittSubspaceNs1048.matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_poly_le_lem_136 {K : Type} [Field K] {s : Set (WittSubspaceNs1048.CombinatoricsGraphNs4 dep)} {U : Submodule K (WittSubspaceNs1048.CoreArithmeticNs16 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem sum_lt_lem_114 (T : Finset ι) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β : ℝ) = WittSubspaceNs1048.wittSubspaceDef_564 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, WittSubspaceNs1048.wittSubspaceDef_564, h]

theorem sum_mem_lem_2068 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (polynomial_rings_prop_of_mvpoly_poly_lem_412 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]]
  exact Finset.sum_congr rfl fun β h => by simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, h]

variable (S : ConvexMeasureNs860 dep)

def matrix_linear_mem_lem_2820 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep) where
  carrier := {φ | (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.matrix_linear_le_lem_1668]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.core_arithmetic_le_lem_1816 _ _ _).trans hφ

theorem convex_measure_lt_lem_2 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem convex_measure_le_lem_26 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem convex_measure_le_lem_600 (d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : 0 ≤ S.IsConvexMeasureLePred102 d β := by
  have := convex_measure_lt_lem_2 S
  unfold ConvexMeasureNs860.IsConvexMeasureLePred102 ConvexMeasureNs1770.IsConvexMeasureLePred102
  positivity
theorem convex_measure_eq_lem_5522 (d w : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    S.IsConvexMeasureLePred102 (d + w) β = S.IsConvexMeasureLePred102 d β + w β / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) := by
  simp only [ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102, Pi.add_apply, Nat.cast_add, add_div]
theorem card_le_lem_242 : Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.card_le_lem_534
  have := S.ok.ε_pos
  have := S.convex_measure_le_lem_744
  rw [S.ok.abelian_heights_eq_lem_1160]
  nlinarith

variable {S} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ}
theorem convex_measure_le_lem_1016 (h : S.GeneralPosition t C₀) {s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} {d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (hd : d ∈ S.core_arithmetic_le_lem (t + s)) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.convex_measure_iff_lem_52.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (convex_measure_le_lem_26 S _) (pow_pos (convex_measure_lt_lem_2 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem convex_measure_le_lem_120 (h : S.GeneralPosition t C₀) : WittSubspaceNs1048.IsSubmodulePrimeAbsLePred S.p dep (CoreArithmeticNs2718 S.p) 1 S.P.N ≤ matrix_linear_mem_lem_2820 S t (S.m.lift (S.X.CoreArithmeticNs16 S.P)) := by
  refine mvpoly_poly_le_lem_136 fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvpoly_poly_abs_exists_lem_6 a t).trans (le_trans (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_) S.card_abs_sum_le_lem_16)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (convex_measure_le_lem_1016 h hd β).1
  rw [← hs, prime_sum_eq_lem] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem convex_measure_le_of_mvpoly_poly_lem {Z : S.Ω.Sub Unit} {v : MatrixLinearNs1568 S.p dep S.P.N → CoreArithmeticNs2718 S.p}
    (core_arithmetic_eq_lem_15176 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ matrix_linear_mem_lem_2820 S t (S.m.lift Z)) : (S.abelianHeightsDef_4 t).suppSumDef v ≤ S.submoduleDef_226 t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
  refine ⟨Sub.submodule_iff_lem_6.2 fun a => (S.abelianHeightsDef_4 t).1.smul_mem (v a) hg, core_arithmetic_eq_lem_15176 ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [matrix_sum_iff_lem_4, ConvexMeasureNs860.coreArithmeticDef_44]

theorem convex_measure_le_lem_2138 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.CoreArithmeticNs16 S.P) := by
  rw [← S.m.prop_fld_2162 Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.convex_measure_le_lem_1184 _)

theorem core_arithmetic_le_lem_4212 {f : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : f ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.matrixLinearDef_58 f ≤ S.m.lift (S.X.CoreArithmeticNs16 S.P) := by
  refine (Sub.core_arithmetic_le_lem_2282 f (le_top.trans S.m.a.G.matrix_linear_eq_lem_8198.ge)).trans ((S.abs_exists_lem_310 hf _).trans ?_)
  refine le_trans (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_) S.card_abs_sum_le_lem_16
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.IsConvexMeasureLePred102 d β := Finset.sum_nonneg fun β _ => convex_measure_le_lem_600 S d β
  show _ ≤ _
  simp only [convex_measure_eq_lem_5522, Finset.sum_add_distrib]
  linarith [card_le_lem_242 S, S.cut, S.ok.prop_fld_1190, S.convex_measure_le_lem_1602, S.convex_measure_le_lem_744]

theorem core_arithmetic_le_lem_1556 (h : S.GeneralPosition t C₀) (z : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep}
    (ha : WittSubspaceNs1048.matrixLinearDef_1512 S.p (WittSubspaceNs1048.wittSubspaceDef_564 T) a ≤ θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) {J : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2)) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58
        (WittSubspaceNs1048.val (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T (WittSubspaceNs1048.wittDef_82 S.p (CoreArithmeticNs2718 S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 ((InjSurjStruct dep T).card * S.P.A - θ)) := by
  rw [Sub.matrix_linear_eq_lem_2128, Sub.matrix_linear_eq_lem_2128]
  refine (Sub.core_arithmetic_le_lem_2282 _ ((Sub.core_arithmetic_le_lem_2282 J (S.mvpoly_poly_abs_exists_lem_6 a t)).trans (S.abs_exists_lem_310 matrix_eq_zero_lem_168 _))).trans ?_
  refine S.m.a.G.matrix_linear_le_lem_1798 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have artin_galois_eq_lem_548 : ∀ β ∈ InjSurjStruct dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.IsConvexMeasureLePred102 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (convex_measure_lt_lem_2 S) _)).2 (by exact_mod_cast hw β)
    linarith [convex_measure_eq_lem_5522 S d w β, (convex_measure_le_lem_1016 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum artin_galois_eq_lem_548)
  rw [← hs, prime_sum_eq_lem] at ha
  simp only [← sum_lt_lem_114, sum_mem_lem_2068] at ha
  have card : ((InjSurjStruct dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.convex_measure_le_lem_1602]) (by linarith [S.convex_measure_le_lem_1602])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem card_le_lem_562 (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittSubspaceNs1048.IsSubmoduleAbsLePred6 S.p dep (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.wittSubspaceDef_564 T) (θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (CoreArithmeticNs2718 S.p) (S.h.e z)) ≤ matrix_linear_mem_lem_2820 S t (S.m.lift (S.submoduleCardDef z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvpoly_poly_le_lem_136 fun a ha => ?_)
  obtain ⟨J, matrix_eq_zero_lem_168, err⟩ := S.h.lift.point z
  have main := (core_arithmetic_le_lem_1556 h (fun β => z β.1.1) T ha matrix_eq_zero_lem_168).trans (convex_measure_le_lem_2138 _)
  have small := (core_arithmetic_le_lem_4212 err ((S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.submoduleCardDef z T θ))
  rw [← Sub.matrix_linear_eq_lem_2128] at small
  have total := (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurable_abs_le_lem_20 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : ConvexMeasureSitesNs B | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := measurableSet_le measurable_const (measurable_eq_lem_82 s t)

theorem convex_measure_le_lem_1760 (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittSubspaceNs1048.IsSubmodulePrimeAbsLePred S.p dep (CoreArithmeticNs2718 S.p) (fun l => ω l) γ ≤ matrix_linear_mem_lem_2820 S t (S.m.lift (S.submoduleDef_106 ω γ)) := by
  refine mvpoly_poly_le_lem_136 fun a (ha : γ ≤ _) => ?_
  refine (S.mvpoly_poly_abs_exists_lem_6 a t).trans (S.m.a.G.combinatorics_graph_le_lem_32 ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.abs_le_lem_954 d).trans (le_trans (S.m.mono ?_) (convex_measure_le_lem_2138 _))
  have measurable_exp_eq_of_cont_lem_2 : MeasurableSet {x : ConvexMeasureSitesNs (WittSubspaceNs1048.ConvexMeasureNs106 dep) | ∀ β, |S.P.y x β - S.IsConvexMeasureLePred102 d β| ≤ 2} := by
    have := S.P.measurable_eq_lem_226 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.matrix_lt_lem_96]
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_abs_lt_lem.inter measurable_exp_eq_of_cont_lem_2) (measurable_abs_le_lem_20 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, sum_ne_zero_of_abs_lem⟩
  rw [← hs, prime_sum_eq_lem] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.IsConvexMeasureLePred102 d β := (abs_le.1 (sum_ne_zero_of_abs_lem β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(convex_measure_le_lem_1016 h hd β).1, S.convex_measure_le_lem_1602]) (ω _).2

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
