module

public import Proofs.CoreArithmetic.CoreArithmeticOrientedNsUnitCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCompactAbsLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section sumDef_404
variable {P : Type}

def sumDef_404 (F : LogPlacedTensorCost P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (core_arithmetic_eq_lem_4396 T y) - core_arithmetic_eq_lem_154 F ℓ G T y

variable {F : LogPlacedTensorCost P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG h_ne_zero_hyp_1506

theorem core_arithmetic_ne_zero_lem_384 (h : CoreArithmeticNs1324 S T) (hT : T ≠ 0) : sumDef_404 F ℓ G S y = sumDef_404 F ℓ G T y := by
  have hS := core_arithmetic_ne_zero_lem_42 h hT
  rw [sumDef_404, sumDef_404, le_antisymm (F.mono _ _ y h.1.tensor_liouville_le_lem_2 hS) (F.mono _ _ y h.2.tensor_liouville_le_lem_2 hT),
    le_antisymm (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 h.1 hS) (matrix_linear_subset_lem_88 hℓ hG h_ne_zero_hyp_1506 h.2 hT)]

theorem core_arithmetic_le_lem_4916 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    sumDef_404 F ℓ G S y ≤ sumDef_404 F ℓ G (tensorKronecker S T) y := by
  rw [sumDef_404, sumDef_404, F.mul S T y hS hT]
  linarith [witt_subspace_le_lem_1092 hℓ hG h_ne_zero_hyp_1506 hS hT, abs_le_lem_2022 hℓ hG h_ne_zero_hyp_1506 hint hT]

theorem core_arithmetic_le_lem_4898 {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → WittSubspaceNs78 V} {w : WittSubspaceNs78 V}
    (hw : CoreArithmeticNs1324 w.sum_iff_lem_44 (sum_eq_lem_390 fun i => (z i).sum_iff_lem_44)) (hS : S ≠ 0) (i : ι) :
    sumDef_404 F ℓ G (tensorKronecker S (z i).sum_iff_lem_44) y ≤ sumDef_404 F ℓ G (tensorKronecker S w.sum_iff_lem_44) y := by
  have e : CoreArithmeticNs1324 (sum_eq_lem_390 fun j => (z j).sum_iff_lem_44)
      (tensorKronecker (z i).sum_iff_lem_44 (sum_eq_lem_390 fun j : {j // j ≠ i} => (z j).sum_iff_lem_44)) :=
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).sum_iff_lem_44 fun v => x v j) i
  have hi := core_arithmetic_ne_zero_lem_108 hS (z i).witt_subspace_ne_zero_lem_298
  have hR := core_arithmetic_ne_zero_lem_310 fun j : {j // j ≠ i} => (z j).witt_subspace_ne_zero_lem_298
  have E := core_arithmetic_eq_lem_15878 (core_arithmetic_prop_lem_518 ⟨CoreArithmeticNs1646.core_arithmetic_eq_lem_114 S, CoreArithmeticNs1646.core_arithmetic_eq_lem_114 S⟩ (core_arithmetic_eq_lem_15878 hw e))
    (core_arithmetic_eq_lem_5548 (core_arithmetic_prop_lem_972 S (z i).sum_iff_lem_44 _))
  rw [core_arithmetic_ne_zero_lem_384 hℓ hG h_ne_zero_hyp_1506 E (core_arithmetic_ne_zero_lem_108 hi hR)]
  exact core_arithmetic_le_lem_4916 hℓ hG h_ne_zero_hyp_1506 hi hR (Integral.sum_eq_lem_390 fun _ => WittSubspaceNs78.witt_subspace_eq_lem_48 _)

end sumDef_404

theorem abs_eventually_lem_38 (F G : Flat) (z : WittSubspaceNs78 V) (y : V → EuclideanPlaneR2) :
    F.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) = G.val (core_arithmetic_eq_lem_4396 z.sum_iff_lem_44 y) := by
  rw [WittSubspaceNs78.sum_iff_lem_44, F.sum_eq_lem_390 _ (fun _ => core_arithmetic_ne_zero_lem_664 _), G.sum_eq_lem_390 _ (fun _ => core_arithmetic_ne_zero_lem_664 _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.tensor_liouville_prop_lem_124, G.tensor_liouville_prop_lem_124]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => isEmptyElim u, G.matrix_linear_prop_lem_2592 _ _ fun u => isEmptyElim u]
  · rw [F.convex_measure_eq_lem_3028, G.convex_measure_eq_lem_3028]

private theorem tendsto_le_lem_48 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem tendsto_le_lem_52 {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem abs_sum_eventually_lem {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {MatrixLinearNs2716 Wo : V → Type} [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h_eq_hyp_66 h j c G : ℝ}

private theorem core_arithmetic_ne_zero_lem_180 (n : ℕ) : CoreArithmeticNs1324 (IsProdEqPred10 n O) (tensorPower n O) :=
  CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem core_arithmetic_ne_zero_lem_136 (h0 : O ≠ 0) (F : LogPlacedTensorCost EuclideanPlaneR2) (n : ℕ) :
    F.val (core_arithmetic_eq_lem_4396 (IsProdEqPred10 n O) y) = n * F.val (core_arithmetic_eq_lem_4396 O y) := by
  have hp := core_arithmetic_ne_zero_lem_650 h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (core_arithmetic_ne_zero_lem_180 n).1.tensor_liouville_le_lem_2 (core_arithmetic_ne_zero_lem_42 (core_arithmetic_ne_zero_lem_180 n) hp))
    (F.mono _ _ y (core_arithmetic_ne_zero_lem_180 n).2.tensor_liouville_le_lem_2 hp)

private theorem core_arithmetic_prop_lem_780 {F : LogPlacedTensorCost EuclideanPlaneR2} (h0 : O ≠ 0) (val_fld_4128 : 0 < h_eq_hyp_66)
    (h_step_hyp_7972 : MatrixLinearReductionNs O y (F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66) c) {n : ℕ} (hn : 1 ≤ n) :
    MatrixLinearReductionNs (IsProdEqPred10 n O) y (F.val (core_arithmetic_eq_lem_4396 (IsProdEqPred10 n O) y) - h_eq_hyp_66) (n * c) := by
  intro G' hG'
  rw [core_arithmetic_ne_zero_lem_136 h0, core_arithmetic_ne_zero_lem_136 h0] at hG'
  have h2 : F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66 ≤ G'.val (core_arithmetic_eq_lem_4396 O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact core_arithmetic_prop_lem_2450 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (CombinatoricsGraphChainNs.tensorPower h0 (h_step_hyp_7972 G' h2) n)

variable (C : MinimalFlatLiouvilleBundle) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : CoreArithmeticNs1902 O ord h)
  (val_fld_4128 : 0 < h_eq_hyp_66) (hj : 0 ≤ j) (h_step_hyp_7972 : MatrixLinearReductionNs O y (C.F.val (core_arithmetic_eq_lem_4396 O y) - h_eq_hyp_66) (IsLogCardSumEqPred Wo - j))
  (hG : Flat.PolynomialRingsNs1990 y ≤ G) (h_ne_zero_hyp_1506 : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh val_fld_4128 hj h_step_hyp_7972 hG h_ne_zero_hyp_1506 hS

private theorem log_sum_le_lem_186 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.PolynomialRingsNs1990 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => core_arithmetic_exists_lem (F := C.F.toLogPlacedTensorCost)
    (hS ℓ hℓ) ((C.F.convex_measure_eq_lem_3028 y).le.trans hG) h_ne_zero_hyp_1506 hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have combinatoricsGraphDef_120 : ∀ ℓ, CoreArithmeticNs1324 (fun x : ∀ v, (Fin n → MatrixLinearNs2716 v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, h_le_hyp_668⟩ := abs_sum_eventually_lem (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * IsLogCardSumEqPred Wo := by
    simp [IsLogCardSumEqPred, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := core_arithmetic_prop_of_log_prime_lem_2 C (T := IsProdEqPred10 n O) (fun x => hO.tensorPower n _)
    (core_arithmetic_ne_zero_lem_42 (core_arithmetic_ne_zero_lem_180 n) (core_arithmetic_ne_zero_lem_650 h0 n)) y (hh.IsProdEqPred10 n) val_fld_4128 (core_arithmetic_prop_lem_780 h0 val_fld_4128 h_step_hyp_7972 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun coeff_ne_zero_of_val_lem =>
      (C.F.mono _ _ y (combinatoricsGraphDef_120 ℓ).1.tensor_liouville_le_lem_2 coeff_ne_zero_of_val_lem).trans
        (((hU ℓ hℓ).2.2.2 ((combinatoricsGraphDef_120 ℓ).1.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem)).trans_eq (by rw [core_arithmetic_ne_zero_lem_136 h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [sumDef_404]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem log_sum_le_lem_190 : ∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G O y ≤ h + j :=
  tendsto_le_lem_52 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => tendsto_le_lem_48 <|
    log_sum_le_lem_186 C hO h0 hh val_fld_4128 hj h_step_hyp_7972 hG h_ne_zero_hyp_1506 hS hκ (η := (Flat.PolynomialRingsNs1990 y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem CoreArithmeticUnitNs.log_sum_le_lem_172 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → EuclideanPlaneR2} {ord : V → ℕ} {h_eq_hyp_66 h j G : ℝ} (val_fld_4128 : 0 < h_eq_hyp_66)
    (hj : 0 ≤ j) (hG : Flat.PolynomialRingsNs1990 y ≤ G) (h_ne_zero_hyp_1506 : 0 < G)
    (matrix_eq_of_mvpoly_poly_lem_14 : CoreArithmeticUnitNs T y ord h j {F | C.F.val (core_arithmetic_eq_lem_4396 T y) - h_eq_hyp_66 ≤ F.val (core_arithmetic_eq_lem_4396 T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * sumDef_404 C.F.toLogPlacedTensorCost ℓ G T y ≤ h + j := by
  obtain ⟨MatrixLinearNs2716, Wo, _, _, O, h_prod_mem_hyp_44, hh, h_step_hyp_7972⟩ := matrix_eq_of_mvpoly_poly_lem_14
  have h_mem_hyp_552 := core_arithmetic_ne_zero_lem_42 h_prod_mem_hyp_44 h0
  have zmodDef_48 : ∀ F' : Flat, F'.val (core_arithmetic_eq_lem_4396 O y) = F'.val (core_arithmetic_eq_lem_4396 T y) := fun F' =>
    le_antisymm (F'.mono _ _ y h_prod_mem_hyp_44.1.tensor_liouville_le_lem_2 h_mem_hyp_552) (F'.mono _ _ y h_prod_mem_hyp_44.2.tensor_liouville_le_lem_2 h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (core_arithmetic_ne_zero_lem_384 (hS ℓ hℓ) ((C.F.convex_measure_eq_lem_3028 y).le.trans hG) h_ne_zero_hyp_1506 h_prod_mem_hyp_44 h0)]
  exact log_sum_le_lem_190 C (h_prod_mem_hyp_44.1.witt_subspace_eq_lem_48 hT) h_mem_hyp_552 hh val_fld_4128 hj
    (fun G' hG' => h_step_hyp_7972 G' (by simpa only [zmodDef_48, Set.mem_setOf_eq] using hG')) hG h_ne_zero_hyp_1506 hS

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticOrientedNs
