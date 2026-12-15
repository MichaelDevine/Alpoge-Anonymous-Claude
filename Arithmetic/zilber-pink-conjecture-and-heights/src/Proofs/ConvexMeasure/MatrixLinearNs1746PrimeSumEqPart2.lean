module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem prime_sum_eq_lem (p : ℕ) (ω : ι → ℝ) (a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep) :
    WittSubspaceNs1048.matrixLinearDef_1512 p ω a = ∑ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [WittSubspaceNs1048.matrixLinearDef_1512, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_poly_le_lem_136 {K : Type} [Field K] {s : Set (WittSubspaceNs1048.CombinatoricsGraphNs4 dep)} {U : Submodule
    K (WittSubspaceNs1048.CoreArithmeticNs16 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem sum_lt_lem_114 (T : Finset ι) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) : (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β : ℝ) =
    WittSubspaceNs1048.wittSubspaceDef_564 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, WittSubspaceNs1048.wittSubspaceDef_564, h]

theorem sum_mem_lem_2068 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (polynomial_rings_prop_of_mvpoly_poly_lem_412 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : ConvexMeasureNs860 dep)

def matrix_linear_mem_lem_2820 (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (CoreArithmeticNs2718 S.p)
    (WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep) where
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

private theorem convex_measure_iff_lem_322 {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ matrix_linear_mem_lem_2820 S t L ↔ (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ φ) ≤ L := Iff.rfl

theorem convex_measure_lt_lem_2 : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem convex_measure_le_lem_26 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem convex_measure_eq_lem_5522 (d w : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    S.IsConvexMeasureLePred102 (d + w) β = S.IsConvexMeasureLePred102 d β + w β / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) := by
  simp [ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102, add_div]
theorem card_le_lem_242 : Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.card_le_lem_534 S.convex_measure_le_lem_744.le
  have := mul_pos S.ok.ε_pos S.convex_measure_le_lem_744
  rw [S.ok.abelian_heights_eq_lem_1160]
  nlinarith

private theorem abelian_heights_le_lem_48 :
    Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106
        dep) * S.P.Δ) := by
  nlinarith [S.convex_measure_le_lem_1602, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))]

variable {S} {t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} {C₀ : ℝ}
theorem convex_measure_le_lem_1016 (h : S.GeneralPosition t C₀) {s : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} {d : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ}
    (hd : d ∈ S.core_arithmetic_le_lem (t + s)) (β : WittSubspaceNs1048.ConvexMeasureNs106 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.IsConvexMeasureLePred102 d β ∧ S.IsConvexMeasureLePred102 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.convex_measure_iff_lem_52.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (convex_measure_le_lem_26 S _) (pow_pos (convex_measure_lt_lem_2 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem convex_measure_le_lem_120 (h : S.GeneralPosition t C₀) : WittSubspaceNs1048.IsSubmodulePrimeAbsLePred S.p dep (CoreArithmeticNs2718 S.p) 1 S.P.N ≤ matrix_linear_mem_lem_2820 S t
    (S.m.lift (S.X.CoreArithmeticNs16 S.P)) := by
  refine mvpoly_poly_le_lem_136 fun a ha => (S.mvpoly_poly_abs_exists_lem_6 a t).trans
    ((S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ?_).trans S.card_abs_sum_le_lem_16)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (convex_measure_le_lem_1016 h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, prime_sum_eq_lem] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := abelian_heights_le_lem_48 S
  show _ ≤ _
  linarith

theorem convex_measure_le_of_mvpoly_poly_lem {Z : S.Ω.Sub Unit} {v : MatrixLinearNs1568 S.p dep S.P.N → CoreArithmeticNs2718 S.p}
    (core_arithmetic_eq_lem_15176 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ matrix_linear_mem_lem_2820 S t (S.m.lift Z)) : (S.abelianHeightsDef_4 t).suppSumDef v ≤
             S.submoduleDef_226 t Z := by
  refine le_inf (Sub.convex_measure_iff_lem.2 fun x hx => ?_) (Sub.convex_measure_iff_lem.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.matrix_linear_iff_lem_1240.1 hx
  · exact Sub.submodule_iff_lem_6.2 fun i => by simpa [Pi.smul_def] using (S.abelianHeightsDef_4 t).1.smul_mem (v i) hw
  · have := Sub.convex_measure_iff_lem.1 ((convex_measure_iff_lem_322 S).1 core_arithmetic_eq_lem_15176) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [matrix_sum_iff_lem_4, ConvexMeasureNs860.coreArithmeticDef_44, map_sum, map_smul]

theorem convex_measure_le_lem_2138 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.CoreArithmeticNs16 S.P) := by
  exact (S.m.prop_fld_2162 Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.convex_measure_le_lem_1184))

theorem core_arithmetic_le_lem_4212 {f : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : f ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep :=
    WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.matrixLinearDef_58 f ≤ S.m.lift (S.X.CoreArithmeticNs16 S.P) := by
  refine (Sub.core_arithmetic_le_lem_2282 f le_top).trans ?_
  rw [← S.m.a.G.matrix_linear_eq_lem_8198]
  refine (S.abs_exists_lem_310 hf _).trans ((S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ?_).trans S.card_abs_sum_le_lem_16)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.IsConvexMeasureLePred102 d' β := fun β => by simp only [ConvexMeasureNs860.IsConvexMeasureLePred102, ConvexMeasureNs1770.IsConvexMeasureLePred102]; positivity
  have := abelian_heights_le_lem_48 S
  have := card_le_lem_242 S
  show _ ≤ _
  simp only [convex_measure_eq_lem_5522, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.prop_fld_1190, S.cut, S.convex_measure_le_lem_744,
      S.convex_measure_le_lem_1602]

theorem core_arithmetic_le_lem_1556 (h : S.GeneralPosition t C₀) (z : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    WittSubspaceNs1048.CombinatoricsGraphNs4 dep}
    (ha : WittSubspaceNs1048.matrixLinearDef_1512 S.p (WittSubspaceNs1048.wittSubspaceDef_564 T) a ≤ θ - 3 * Fintype.card
        (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) {J : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282}
    (matrix_eq_zero_lem_168 : J ∈ WittSubspaceNs1048.abs_exists_lem_108 S.p (CoreArithmeticNs2718 S.p) (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2)) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58
        (WittSubspaceNs1048.val (dep := WittSubspaceNs1048.convexMeasureDef_112 dep) S.m.a.T (WittSubspaceNs1048.wittDef_82 S.p (CoreArithmeticNs2718
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T)) 0 ((InjSurjStruct dep T).card * S.P.A - θ)) := by
  rw [Sub.matrix_linear_eq_lem_2128, Sub.matrix_linear_eq_lem_2128]
  refine (Sub.core_arithmetic_le_lem_2282 _ (Sub.core_arithmetic_le_lem_2282 _ (S.mvpoly_poly_abs_exists_lem_6 a t))).trans
    ((Sub.core_arithmetic_le_lem_2282 _ (S.abs_exists_lem_310 matrix_eq_zero_lem_168 _)).trans (S.m.a.G.matrix_linear_le_lem_1798 fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.mvpoly_poly_det_exists_lem_2 + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (convex_measure_lt_lem_2 S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ InjSurjStruct dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ InjSurjStruct dep T, (S.P.A + S.P.Δ - 3 - S.IsConvexMeasureLePred102 (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (convex_measure_le_lem_1016 h hd' β).2; rw [convex_measure_eq_lem_5522]; linarith [hb β]
  rw [← hs, prime_sum_eq_lem] at ha
  simp only [← sum_lt_lem_114, sum_mem_lem_2068] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((InjSurjStruct dep T).card : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.convex_measure_le_lem_1602
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem card_le_lem_562 (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittSubspaceNs1048.IsSubmoduleAbsLePred6 S.p dep (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.wittSubspaceDef_564 T) (θ - 3 * Fintype.card
        (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (CoreArithmeticNs2718 S.p) (S.h.e z)) ≤ matrix_linear_mem_lem_2820 S t (S.m.lift (S.submoduleCardDef z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine mvpoly_poly_le_lem_136 fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, matrix_eq_zero_lem_168, h_sum_hyp_8⟩ := S.h.lift.point z
  refine (convex_measure_iff_lem_322 S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ((Sub.matrix_linear_eq_lem_2128 _ _ _).le.trans
    ((core_arithmetic_le_lem_4212 h_sum_hyp_8 _).trans (S.m.mono le_sup_right)))
    ((core_arithmetic_le_lem_1556 h (fun β => z β.1.1) T ha matrix_eq_zero_lem_168).trans (convex_measure_le_lem_2138 _)))

theorem measurable_abs_le_lem_20 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : ConvexMeasureSitesNs B | c ≤ matrix_linear_prop_of_mvpoly_poly_lem_16 s t ω} := by
  exact measurableSet_le measurable_const (measurable_eq_lem_82 s t)

theorem convex_measure_le_lem_1760 (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittSubspaceNs1048.IsSubmodulePrimeAbsLePred S.p dep (CoreArithmeticNs2718 S.p) (fun l => ω l) γ ≤ matrix_linear_mem_lem_2820 S t (S.m.lift (S.submoduleDef_106 ω γ)) := by
  refine mvpoly_poly_le_lem_136 fun a ha => (S.mvpoly_poly_abs_exists_lem_6 a t).trans (S.m.a.G.combinatorics_graph_le_lem_32 fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.abs_le_lem_954 d).trans ((convex_measure_le_lem_2138 _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.matrix_lt_lem_96]
  have hy := S.P.measurable_eq_lem_226 (B := WittSubspaceNs1048.ConvexMeasureNs106 dep)
  refine S.X.C.convex_measure_le_of_measurable_lem_48 (S.P.measurable_abs_lt_lem.inter (by measurability)) (measurable_abs_le_lem_20 _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨core_arithmetic_eq_lem_15176, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, prime_sum_eq_lem] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (convex_measure_le_lem_1016 h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (core_arithmetic_eq_lem_15176 β).1
  simp only [ConvexMeasureNs1122.y, polynomial_rings_eq_lem_2610] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (NNReal.coe_nonneg _)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.MatrixLinearNs1746
