module

public import Proofs.CoreArithmetic.CoreArithmeticOrientedNsUnitCoreArithmeticEq
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCompactAbsLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section sumDef_404
variable {P : Type}

def sumDef_404 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (core_arithmetic_eq_lem_4396 T y) - core_arithmetic_eq_lem_154 F ℓ G T y

variable {F : LogPlacedTensorCost P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_ne_zero_hyp_1506

theorem core_arithmetic_ne_zero_lem_384 (h : CoreArithmeticNs1324 S T) (hT : T ≠ 0) : sumDef_404 F ℓ G S y = sumDef_404 F ℓ G T y := by
  rw [sumDef_404, sumDef_404, F.congr h,
    le_antisymm (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 h.1 (core_arithmetic_ne_zero_lem_42 h hT)) (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 h.2 hT)]

theorem core_arithmetic_le_lem_4916 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    sumDef_404 F ℓ G S y ≤ sumDef_404 F ℓ G (tensorKronecker S T) y := by
  rw [sumDef_404, sumDef_404, F.mul _ _ y hS hT]
  linarith [witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 hS hT, abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 hint hT]

theorem core_arithmetic_le_lem_4898 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → WittSubspaceNs78 V} {w : WittSubspaceNs78 V}
    (hw : CoreArithmeticNs1324 w.sum_iff_lem_44 (sum_eq_lem_390 fun i => (z i).sum_iff_lem_44)) (hS : S ≠ 0) (i : ι) :
    sumDef_404 F ℓ G (tensorKronecker S (z i).sum_iff_lem_44) y ≤ sumDef_404 F ℓ G (tensorKronecker S w.sum_iff_lem_44) y := by
  let r := sum_eq_lem_390 fun k : {k // k ≠ i} => (z k).sum_iff_lem_44
  have hr : r ≠ 0 := core_arithmetic_ne_zero_lem_310 fun k => (z k).witt_subspace_ne_zero_lem_298
  have hsplit : CoreArithmeticNs1324 (sum_eq_lem_390 fun i => (z i).sum_iff_lem_44) (tensorKronecker (z i).sum_iff_lem_44 r) :=
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : CoreArithmeticNs1324 (tensorKronecker (tensorKronecker S (z i).sum_iff_lem_44) r) (tensorKronecker S w.sum_iff_lem_44) := core_arithmetic_eq_lem_15878 (core_arithmetic_prop_lem_972 ..)
    (core_arithmetic_prop_lem_518 ⟨CoreArithmeticNs1646.core_arithmetic_eq_lem_114 S, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 S⟩ (core_arithmetic_eq_lem_5548 (core_arithmetic_eq_lem_15878 hw hsplit)))
  rw [← core_arithmetic_ne_zero_lem_384 hℓ hG h_ne_zero_hyp_1506 he (core_arithmetic_ne_zero_lem_108 hS w.witt_subspace_ne_zero_lem_298)]
  exact core_arithmetic_le_lem_4916 hℓ hG h_ne_zero_hyp_1506 (core_arithmetic_ne_zero_lem_108 hS (z i).witt_subspace_ne_zero_lem_298) hr (Integral.sum_eq_lem_390 fun k => (z k).witt_subspace_eq_lem_48)

end sumDef_404

theorem abs_eventually_lem_38 (F G : Flat) (z : WittSubspaceNs78 V) (y : V → EuclideanPlaneR2) : F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) = G.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) := by
  rw [WittSubspaceNs78.sum_iff_lem_44, F.sum_eq_lem_390 _ fun _ => core_arithmetic_ne_zero_lem_664 _, G.sum_eq_lem_390 _ fun _ => core_arithmetic_ne_zero_lem_664 _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.tensor_liouville_prop_lem_124, G.tensor_liouville_prop_lem_124]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [LogPlacedTensorCost.g, LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => hS.elim u, G.matrix_linear_prop_lem_2592 _ _ fun u => hS.elim u]
  · rw [F.convex_measure_eq_lem_3028, G.convex_measure_eq_lem_3028]

private theorem tendsto_le_lem_48 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem tendsto_le_lem_52 {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem abs_sum_eventually_lem {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {MatrixLinearNs2716 Wo : V → Type} [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ}
  {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h_eq_hyp_66 h j c G : ℝ}

private def IsCoreArithmeticEqPred1086 (n : ℕ) (v : V) : (Fin n → MatrixLinearNs2716 v) × (Fin n → Wo v) ≃ (Fin n → MatrixLinearNs2716 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)] in
private theorem core_arithmetic_eq_lem_12486 (n : ℕ) (x) : IsProdEqPred10 n O x = tensorPower n O fun v => IsCoreArithmeticEqPred1086 n v (x v) := rfl

private theorem core_arithmetic_ne_zero_lem_136 (F : LogPlacedTensorCost EuclideanPlaneR2) (n : ℕ) : F.val (core_arithmetic_eq_lem_4396 (IsProdEqPred10 n O) y) = n * F.val (core_arithmetic_eq_lem_4396 O y) := by
  rw [F.congr (CoreArithmeticNs1324.core_arithmetic_prop_lem_14 _ (core_arithmetic_eq_lem_12486 n)), F.pow]

private theorem core_arithmetic_prop_lem_780 {F : LogPlacedTensorCost EuclideanPlaneR2} (h0 : O ≠ 0) (val_fld_4128 : 0 < h_eq_hyp_66) (h_step_hyp_7972 : MatrixLinearReductionNs O y (F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66) c)
    {n : ℕ} (hn : 1 ≤ n) : MatrixLinearReductionNs (IsProdEqPred10 n O) y (F.val (core_arithmetic_eq_lem_4396 (IsProdEqPred10 n O) y) - h_eq_hyp_66) (n * c) := by
  intro G hG
  refine core_arithmetic_prop_lem_2450 _ (core_arithmetic_eq_lem_12486 n) ((h_step_hyp_7972 G ?_).tensorPower h0 n)
  rw [core_arithmetic_ne_zero_lem_136, core_arithmetic_ne_zero_lem_136] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem prime_ne_zero_lem_40 (n : ℕ) : IsLogCardSumEqPred (fun v => Fin n → Wo v) = n * IsLogCardSumEqPred Wo := by
  simp [IsLogCardSumEqPred, mul_sum]

variable (C : MinimalFlatLiouvilleBundle) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : CoreArithmeticNs1902 O ord h) (val_fld_4128 : 0 < h_eq_hyp_66)
  (hj : 0 ≤ j) (h_step_hyp_7972 : MatrixLinearReductionNs O y (C.F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66) (IsLogCardSumEqPred Wo - j)) (hG : Flat.PolynomialRingsNs1990 y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh val_fld_4128 hj h_step_hyp_7972 hG h_ne_zero_hyp_1506 hS

private theorem log_sum_le_lem_186 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.PolynomialRingsNs1990 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.convex_measure_eq_lem_3028 y).trans_le hG
  have core_arithmetic_eq_lem_7230 := (eventually_all_finset S).2 fun ℓ hℓ => LiouvilleMeasureExtraction.core_arithmetic_exists_lem (hS ℓ hℓ) hg h_ne_zero_hyp_1506 hO h0 hκ.1
  filter_upwards [core_arithmetic_eq_lem_7230, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU h_integral_hyp_50 hb zmodDef_48 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩ := abs_sum_eventually_lem (mul_nonneg n.cast_nonneg hj)
  have he := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 _ (core_arithmetic_eq_lem_12486 (O := O) n)
  have core := core_arithmetic_prop_of_log_prime_lem_2 C (he.1.witt_subspace_eq_lem_48 (hO.tensorPower n)) (core_arithmetic_ne_zero_lem_42 he (core_arithmetic_ne_zero_lem_650 h0 n)) y (hh.IsProdEqPred10 n) val_fld_4128
    (core_arithmetic_prop_lem_780 h0 val_fld_4128 h_step_hyp_7972 hn1) hR ((prime_ne_zero_lem_40 n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => IsCoreArithmeticEqPred1086 n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => h_integral_hyp_50 ℓ hℓ _, fun coeff_ne_zero_of_val_lem => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : CoreArithmeticNs1324 (fun x => U ℓ fun v => IsCoreArithmeticEqPred1086 n v (x v)) (U ℓ) := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 _ fun _ => rfl
    rw [C.F.congr hU', core_arithmetic_ne_zero_lem_136]
    exact zmodDef_48 ℓ hℓ (hU'.1.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem)

private theorem log_sum_le_lem_172 : ∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y ≤ h + j := by
  refine tendsto_le_lem_52 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.PolynomialRingsNs1990 y * Real.log 4 + 1) / κ
  have hη : Flat.PolynomialRingsNs1990 y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine tendsto_le_lem_48 (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((log_sum_le_lem_186 C hO h0 hh val_fld_4128 hj h_step_hyp_7972 hG h_ne_zero_hyp_1506 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem CoreArithmeticUnitNs.log_sum_le_lem_172 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h_eq_hyp_66 h j G : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66) (hj : 0 ≤ j) (hG : Flat.PolynomialRingsNs1990 y ≤ G)
    (h_ne_zero_hyp_1506 : 0 < G) (matrix_eq_of_mvpoly_poly_lem_14 : CoreArithmeticUnitNs T y ord h j {F | C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66 ≤ F.val (core_arithmetic_eq_lem_4396 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G T y ≤ h + j := by
  obtain ⟨MatrixLinearNs2716, Wo, _, _, O, he, hh, h_step_hyp_7972⟩ := matrix_eq_of_mvpoly_poly_lem_14
  have h_step_hyp_16906 : MatrixLinearReductionNs O y (C.F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66) (IsLogCardSumEqPred Wo - j) := fun F hF =>
    h_step_hyp_7972 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (CoreArithmeticOrientedNs.log_sum_le_lem_172 C (he.1.witt_subspace_eq_lem_48 hT) (core_arithmetic_ne_zero_lem_42 he h0) hh val_fld_4128 hj h_step_hyp_16906 hG h_ne_zero_hyp_1506 hS)
  rw [core_arithmetic_ne_zero_lem_384 (hS ℓ hℓ) ((C.F.convex_measure_eq_lem_3028 y).trans_le hG) h_ne_zero_hyp_1506 he h0]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
