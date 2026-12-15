module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiPowersMatrix440Part2
public import Proofs.TensorLiouville.TensorLiouvilleNs2TensorLiouvilleStruct36Part2
public import Proofs.ConvexMeasure.TensorLiouvilleNs2ConvexMeasureEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

variable {F F' : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {r : PolynomialRingsNs2058 (IsCoreArithmeticExistsPred16 I) (IsCoreArithmeticExistsPred16 I)}

theorem CoreArithmeticNs584.core_arithmetic_eq_of_disjoint_lem {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CoreArithmeticNs584 F F' I r)
    (h₀ : CombinatoricsGraphNs448 F r₀) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (ConvexMeasureNs406 matrixDef_658))
    (a : ι → Tag (ConvexMeasureNs406 matrixDef_658)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, CombinatoricsGraphNs406 I (b k).c) (ha : ∀ i, CombinatoricsGraphNs406 I (a i).c) :
    r.N (Tag.map (coreArithmeticDef_2874 I) ∘ b) (Tag.map (coreArithmeticDef_2874 I) ∘ a) m = r₀.N b a m := by
  apply NNReal.coe_injective
  refine tendsto_nhds_unique (h _ _ m) ?_
  refine ((h₀ I b a m hb ha).comp tendsto_eq_lem_412).congr fun z =>
    tensor_liouville_eq_of_matrix_lem_34 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, tensor_liouville_eq_lem_262 (hb k), one_mul]
    exact tensor_liouville_eq_lem_746 _
  · simp only [Function.comp, Tag.map, one_mul]
    exact tensor_liouville_eq_lem_288 (tensor_liouville_eq_lem_148 (tensor_liouville_eq_lem_326 (ha i) z)) _

theorem CoreArithmeticNs584.core_arithmetic_prop_lem_3234 (hF : F.WittSubspaceNs908) (h : CoreArithmeticNs584 F F' I r) (p : TensorLiouvilleStruct48 I) :
    r.CoreArithmeticNs898 (.inr p) (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) :=
  TensorLiouvilleNs54.core_arithmetic_prop_lem_3234 F one_pos @h tensor_liouville_prop_of_abs_lem_4 (.of_forall fun z => (tensor_liouville_eq_lem_964 z).2) (tensor_liouville_eventually_lem_32 hF p)

theorem CoreArithmeticNs584.tendsto_log_eq_lem_14 (h : CoreArithmeticNs584 F F' I r) (p : TensorLiouvilleStruct48 I) (hx : CombinatoricsGraphNs406 I x) :
    Tendsto (fun z : ℕ × ArtinGaloisDegreeNs => (mvpoly_poly_eq_lem_28 1 (lin_indep_exists_lem F I (.inr p) z) (tensorLiouvilleDef_174 I z.2.2.2 x)).ex F 1)
      ncard_abs_lt_of_card_lem (𝓝 (r.mvpoly_poly_eq_lem ⟨.inr p, 0⟩ ⟨coreArithmeticDef_2874 I x, 0⟩)) :=
  (TensorLiouvilleNs54.mvpoly_poly_eq_lem F @h _ _).congr fun z => tensor_liouville_eq_lem_238 one_pos (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_326 hx z)

theorem tendsto_lt_lem_6 {ϑ p : ℝ} (hp : p < ϑ) :
    ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have e : Tendsto (fun n : ℕ => ϑ ^ (1 + (1 / (n + 1) : ℝ))) atTop
      (𝓝 (ϑ ^ (1 : ℝ))) := by
    refine tendsto_const_nhds.rpow ?_ (Or.inr one_pos)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  exact (Real.rpow_one ϑ ▸ e).eventually_const_lt hp

theorem CoreArithmeticNs584.target (hF : F.WittSubspaceNs908) (h : CoreArithmeticNs584 F F' I r) (hx : CombinatoricsGraphNs406 I x)
    (hσ : 0 < combinatoricsGraphDef_620 I x) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) (b : ℝ) :
    ExpStruct12 r (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun y => coreArithmeticDef_2874 I (IsCombinatoricsGraphLePred62 x y)) (combinatoricsGraphDef_620 I x) b
      (IsTensorLiouvilleLtPred4 I x b) := by
  rw [tensor_liouville_eq_lem_926 hx hσ]
  constructor
  · exact CoreArithmeticNs584.core_arithmetic_prop_lem_3234 hF @h _
  · intro y hy
    refine le_of_forall_gt_imp_ge_of_dense fun q hq => le_of_tendsto
      (CoreArithmeticNs584.tendsto_log_eq_lem_14 @h _ (hx.IsCombinatoricsGraphLePred62 y)) (tensor_liouville_eventually_lem_30 fun m => .of_forall fun n => ?_)
    exact core_arithmetic_eventually_of_exp_lem hF hx hσ core_arithmetic_eq_lem_15176 (tensor_liouville_mem_lem_40 n).1 (tensor_liouville_mem_lem_40 m) hy hq
  · refine le_of_forall_lt_imp_le_of_dense fun q hq => ?_
    rw [convex_measure_eq_lem_6984]
    refine ge_of_tendsto (CoreArithmeticNs584.tendsto_log_eq_lem_14 @h _ (combinatorics_graph_lt_lem_304 I))
      (tensor_liouville_eventually_lem_30 fun m => (tendsto_lt_lem_6 hq).mono fun n hn => ?_)
    filter_upwards [core_arithmetic_eventually_lem_86 hF hx hσ core_arithmetic_eq_lem_15176 (tensor_liouville_mem_lem_40 n).1 (tensor_liouville_mem_lem_40 m) hn]
      with Ξ h_step_hyp_60028
    filter_upwards [h_step_hyp_60028] with j hj
    exact hj.trans_eq (tensor_liouville_eq_lem_238 one_pos (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_148 abs_eq_lem_546))

theorem core_arithmetic_prop_lem_1298 {C R : Type} {r : PolynomialRingsNs2058 C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ}
    (hσ : 0 < σ) (h : ExpStruct12 r.matrix_lt_lem c₀ pr σ (-b) u) : ExpStruct4 r c₀ pr σ b u :=
  ⟨CoreArithmeticNs760.CoreArithmeticNs898.core_arithmetic_eq_lem_22914 h.below,
    fun y hy => by simpa only [matrix_eq_lem_1268, mul_neg] using h.kill y hy,
    (measurable_abs_le_lem_22 hσ b).trans (h.mass.trans_eq (matrix_eq_lem_1268 r _ _))⟩

def absDef_450 (F : Flat) (I : Finset matrixDef_658) : Option (TensorLiouvilleStruct48 I) → ∀ σ : ArtinGaloisDegreeNs, TensorLiouvilleTellNs (CMFieldProperties I σ.2.2)
  | none, _ => TensorLiouvilleTellNs.polynomialRingsDef_20 _
  | some p, σ => (IsAbsEqPred8 F I p σ).matrix_lt_lem

def IsCoreArithmeticEventuallyPred2 (I : Finset matrixDef_658) (o : Option (TensorLiouvilleStruct48 I)) : IsCoreArithmeticExistsPred16 I := o.elim (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) .inr

theorem abs_eventually_lem_12 (I : Finset matrixDef_658) :
    ∀ᶠ σ in (tot_deg_ne_zero_lem_2 : Filter ArtinGaloisDegreeNs), Nonempty (CMFieldProperties I σ.2.2) :=
  (tendsto_eq_lem_256.eventually_ge_atTop #I).mono fun _ => CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem

theorem core_arithmetic_eq_of_abs_lem_34 : ConvexMeasureNs784 (tot_deg_ne_zero_lem_2 : Filter ArtinGaloisDegreeNs) (absDef_450 F I)
  | none => ⟨0, .of_forall fun _ => by simp [absDef_450, TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20]⟩
  | some p => by simpa only [absDef_450, TensorLiouvilleTellNs.euclid_norm_eq_lem_6] using abs_eq_lem_784 p

theorem core_arithmetic_eq_lem_14270 (hm : CombinatoricsGraphNs60 F F') (hF' : F'.WittSubspaceNs908) :
    ConvexMeasureNs2014 F (tot_deg_ne_zero_lem_2 : Filter ArtinGaloisDegreeNs) (absDef_450 F' I)
      fun (_ : Unit) σ => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I σ.2.2) := by
  intro c _
  refine ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_eq_lem_256.eventually_ge_atTop #I] with σ hσ
  have := CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem hσ
  cases c with
  | none =>
    exact (tensor_liouville_eq_lem_238 one_pos (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η) (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η)).trans_le
      (tensor_liouville_eq_lem_458 F zero_le_one 1).le
  | some p =>
    rw [absDef_450, ← tensor_liouville_eq_lem_140, matrix_le_lem_156 hm]
    refine (tensor_liouville_le_lem_178 one_pos (core_arithmetic_eq_zero_lem_158 hF' hη.1.le _ hσ).le _).trans ?_
    exact (tensor_liouville_eq_lem_238 one_pos (tensor_liouville_eq_lem_746 _) (tensor_liouville_lt_lem_8 (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 η))).trans_le
      (tensor_liouville_eq_lem_458 F' zero_le_one 1).le

theorem core_arithmetic_prop_lem_708 (c : Option (TensorLiouvilleStruct48 I)) (z : ℕ × ArtinGaloisDegreeNs) :
    (tensorLiouvilleDef_114 F I (IsCoreArithmeticEventuallyPred2 I c) z).Eqv (matrixDef_808 (absDef_450 F I) c z) := by
  cases c with
  | none => exact tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_54 z) (tensor_liouville_eq_lem_148 (TensorLiouvilleTellNs.tensor_liouville_eq_lem_936 _))
  | some p => rw [matrixDef_808, absDef_450, ← tensor_liouville_eq_lem_140]; exact tensor_liouville_eq_lem_746 _

private theorem CoreArithmeticNs584.core_arithmetic_prop_lem_1406 (hm : CombinatoricsGraphNs60 F F') (hF' : F'.WittSubspaceNs908) (h : CoreArithmeticNs584 F F' I r)
    (p : TensorLiouvilleStruct48 I) : r.MatrixStruct16 (.inr p) (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) :=
  CoreArithmeticNs760.CoreArithmeticNs898.core_arithmetic_eq_lem_22914 (CoreArithmeticNs584.core_arithmetic_prop_lem_3234 hF' (CoreArithmeticNs584.matrix_lt_lem hm @h) p)

theorem CoreArithmeticNs584.core_arithmetic_prop_of_matrix_lem_18 (hm : CombinatoricsGraphNs60 F F') (hF : F.WittSubspaceNs908) (hF' : F'.WittSubspaceNs908)
    (h : CoreArithmeticNs584 F F' I r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → IsCoreArithmeticExistsPred16 I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, ∃ o, IsCoreArithmeticEventuallyPred2 I o = a i) :
    (r.N (fun _ : ρ => ⟨coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
        (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun i => ⟨a i, 0⟩) v
        + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => IsCoreArithmeticEventuallyPred2 I (o i) := funext fun i => (ho i).symm
  let r' : PolynomialRingsNs2058 (Option (TensorLiouvilleStruct48 I)) Unit :=
    r.pull (Tag.IsTensorLiouvilleEqPred8 (IsCoreArithmeticEventuallyPred2 I)) (Tag.IsTensorLiouvilleEqPred8 fun _ => coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
  have hrk : TensorLiouvilleNs54 F (A := fun z : ℕ × ArtinGaloisDegreeNs => CMFieldProperties I z.2.2.2) ncard_abs_lt_of_card_lem 1
      (matrixDef_808 (absDef_450 F' I)) (fun _ _ => TensorLiouvilleTellNs.polynomialRingsDef_20 _) r' :=
    TensorLiouvilleNs54.congr F one_pos (TensorLiouvilleNs54.pull F @h (IsCoreArithmeticEventuallyPred2 I) fun _ : Unit => coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20)
      (fun c => .of_forall (core_arithmetic_prop_lem_708 c)) fun _ => .of_forall tensor_liouville_eq_lem_964
  have below : ∀ c, r'.MatrixStruct16 c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.IsTensorLiouvilleEqPred8 (IsCoreArithmeticEventuallyPred2 I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨IsCoreArithmeticEventuallyPred2 I c, t⟩ (Tag.map (IsCoreArithmeticEventuallyPred2 I) ∘ a) := by
        intro c; funext o; cases o <;> rfl
      simp only [r', CoreArithmeticNs760.pull, e]
      exact CoreArithmeticNs584.core_arithmetic_prop_lem_1406 hm hF' @h p _ _ m t
  have pure := tensor_liouville_prop_lem_184 hF (abs_eventually_lem_12 I) core_arithmetic_eq_of_abs_lem_34 (core_arithmetic_eq_lem_14270 hm hF')
    (c₀ := none) (.of_forall fun _ => tensor_liouville_eq_lem_746 _) @hrk below o v hc
  simp only [r', CoreArithmeticNs760.pull, Sum.comp_elim] at pure
  exact pure

theorem matrix_eq_of_exp_lem {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : PolynomialRingsNs2058 C R}
    {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.matrix_lt_lem.N (fun _ : ρ => ⟨c₀, 0⟩)
        (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.matrix_lt_lem.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose
        + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v
        + Fintype.card ρ := by
  rw [r.core_arithmetic_eq_of_matrix_lem_642, r.core_arithmetic_eq_of_matrix_lem_642, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.mvpoly_poly_eq_lem_14, neg_zero] using h

theorem core_arithmetic_exists_lem_988 {c : IsCoreArithmeticExistsPred16 I} {g : ℝ → ℝ}
    (h : c = coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 ∨ ∃ x b, CombinatoricsGraphNs406 I x ∧ 0 < combinatoricsGraphDef_620 I x ∧ c = IsTensorLiouvilleLtPred4 I x (g b)) :
    ∃ o, IsCoreArithmeticEventuallyPred2 I o = c := by
  obtain rfl | ⟨x, b, hx, hσ, rfl⟩ := h
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (tensor_liouville_eq_lem_926 hx hσ _).symm⟩

structure ConvexMeasureNs30 (F F' : Flat) (r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)) : Prop where
  mirror : CombinatoricsGraphNs60 F F'
  IsMvpolyPolySuppLePred16 : F.WittSubspaceNs908
  val_fld_6202 : F'.WittSubspaceNs908
  val_fld_2624 : CombinatoricsGraphNs448 F r₀
  wittSubspaceDef_60 : CombinatoricsGraphNs402 r₀

variable {r₀ : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (S : ConvexMeasureNs30 F F' r₀) (h : CoreArithmeticNs584 F F' I r)
include S h

theorem ConvexMeasureNs30.combinatorics_graph_lt_lem_2 (x : ConvexMeasureNs406 matrixDef_658) (b : ℝ) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) :
    ExpStruct4 r (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun y => coreArithmeticDef_2874 I (IsCombinatoricsGraphLePred62 x y)) (combinatoricsGraphDef_620 I x) b
      (IsTensorLiouvilleLtPred4 I x (-b)) :=
  core_arithmetic_prop_lem_1298 hσ <| CoreArithmeticNs584.target S.val_fld_6202 (CoreArithmeticNs584.matrix_lt_lem S.mirror @h) hx hσ
    (convex_measure_eq_lem_4530 S.mirror S.val_fld_2624 S.wittSubspaceDef_60 hx) (-b)

theorem ConvexMeasureNs30.target (x : ConvexMeasureNs406 matrixDef_658) (b : ℝ) (hx : CombinatoricsGraphNs406 I x) (hσ : 0 < combinatoricsGraphDef_620 I x) :
    ExpStruct12 r (coreArithmeticDef_2874 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20) (fun y => coreArithmeticDef_2874 I (IsCombinatoricsGraphLePred62 x y)) (combinatoricsGraphDef_620 I x) b (IsTensorLiouvilleLtPred4 I x b) :=
  CoreArithmeticNs584.target S.IsMvpolyPolySuppLePred16 @h hx hσ (convex_measure_eq_lem_7534 S.val_fld_2624 S.wittSubspaceDef_60 hx) b

omit S h in
def ConvexMeasureNs30.mvpolyPolyDef_6 (S : ConvexMeasureNs30 F F' r₀) (h : CoreArithmeticNs584 F F' I r) (hs : r.HasHasseSchmidtDerivationKernel) :
    MatrixStruct58 r₀ I where
  C := IsCoreArithmeticExistsPred16 I
  R := IsCoreArithmeticExistsPred16 I
  r := r
  pc := coreArithmeticDef_2874 I
  pr := coreArithmeticDef_2874 I
  mvpoly_poly_ideal_mem_lem_34 x b := IsTensorLiouvilleLtPred4 I x (-b)
  sτ := IsTensorLiouvilleLtPred4 I
  matrixDef_46 := hs
  agree := CoreArithmeticNs584.core_arithmetic_eq_of_disjoint_lem @h S.val_fld_2624
  source := S.combinatorics_graph_lt_lem_2 @h
  target := S.target @h
  core_arithmetic_prop_of_matrix_lem_18 a v _ hc ha :=
    CoreArithmeticNs584.core_arithmetic_prop_of_matrix_lem_18 S.mirror S.IsMvpolyPolySuppLePred16 S.val_fld_6202 @h a v hc fun i => core_arithmetic_exists_lem_988 (ha i)
  core_arithmetic_prop_of_matrix_lem_22 b v _ hc hb := matrix_eq_of_exp_lem (CoreArithmeticNs584.core_arithmetic_prop_of_matrix_lem_18 S.mirror.symm S.val_fld_6202 S.IsMvpolyPolySuppLePred16
    (CoreArithmeticNs584.matrix_lt_lem S.mirror @h) b v.transpose hc fun k => core_arithmetic_exists_lem_988 (g := id) (hb k))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
