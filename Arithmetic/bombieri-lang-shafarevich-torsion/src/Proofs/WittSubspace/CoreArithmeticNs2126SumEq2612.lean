import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients

noncomputable section
namespace Arithmetic2.PointBounds.CoreArithmeticNs2126
open NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.EffectiveForm (Bounded2 Exceptional Tangent2 matrixDetDef_4)
open Fintype (card)

def sum_eq_lem_2612 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def wittSubspaceDef_86 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def matrixDetDef_66 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem matrix_det_eq_lem_152 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (matrixDetDef_66 s (wittSubspaceDef_86 k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (matrixDetDef_66 s (wittSubspaceDef_86 none t) : F)) = 1 := by
      ext s t
      simp [matrixDetDef_66, wittSubspaceDef_86, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (matrixDetDef_66 s (wittSubspaceDef_86 (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [matrixDetDef_66, wittSubspaceDef_86, Matrix.mul_apply]
        · simp [matrixDetDef_66, wittSubspaceDef_86, Matrix.mul_apply, hs]
      · simp [matrixDetDef_66, wittSubspaceDef_86, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

theorem prod_eq_lem_332 {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : matrixDetDef_4 z matrixDetDef_66 (wittSubspaceDef_86 k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => matrixDetDef_66 s (wittSubspaceDef_86 k t) / z (wittSubspaceDef_86 k t)) =
      (Matrix.of fun s t : Fin n => (matrixDetDef_66 s (wittSubspaceDef_86 k t) : F)) *
        Matrix.diagonal fun t => (z (wittSubspaceDef_86 k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [matrixDetDef_4, hM, Matrix.det_mul, matrix_det_eq_lem_152, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [wittSubspaceDef_86, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (wittSubspaceDef_86 (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [wittSubspaceDef_86]
      · exact Finset.prod_congr rfl fun t ht => by simp [wittSubspaceDef_86, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

theorem log_height_eq_zero_lem_4 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have coeff_ne_zero_of_val_lem : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have core_arithmetic_eq_lem_15176 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq coeff_ne_zero_of_val_lem]
  simp [core_arithmetic_eq_lem_15176]

def IsLogHeightFinrankLogEqZeroPred {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem log_height_finrank_log_le_lem_20 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (sum_eq_lem_2612 x) := by
  have hA : logHeight (IsLogHeightFinrankLogEqZeroPred (F := F) n) = 0 := by
    refine log_height_eq_zero_lem_4 _ (fun e => ?_) (0, none) (by simp [IsLogHeightFinrankLogEqZeroPred])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [IsLogHeightFinrankLogEqZeroPred, hj]
    · by_cases hj : j = 0
      · simp [IsLogHeightFinrankLogEqZeroPred, hj]
      · by_cases h : j = i.succ <;> simp [IsLogHeightFinrankLogEqZeroPred, hj, h]
  have hy : (fun j => ∑ k, IsLogHeightFinrankLogEqZeroPred n (j, k) * sum_eq_lem_2612 x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [IsLogHeightFinrankLogEqZeroPred, sum_eq_lem_2612, Fintype.sum_option]
    | succ i => simp [IsLogHeightFinrankLogEqZeroPred, sum_eq_lem_2612, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (IsLogHeightFinrankLogEqZeroPred (F := F) n) (sum_eq_lem_2612 x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ WittSubspaceNs1084.logNorm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem fin_place_abs_sum_exists_lem {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, sum_eq_lem_2612 x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem coeff_eq_of_val_lem {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, sum_eq_lem_2612 x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, matrixDetDef_4 (sum_eq_lem_2612 x) matrixDetDef_66 (a w) ≠ 0) ∧ (∀ w, matrixDetDef_4 (sum_eq_lem_2612 x) matrixDetDef_66 (b w) ≠ 0) ∧
      logHeight (sum_eq_lem_2612 x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        WittSubspaceNs1084.logNorm w ≤ infPlaceFinPlaceDef_4 (matrixDetDef_4 (sum_eq_lem_2612 x) matrixDetDef_66) (fun I s => sum_eq_lem_2612 x (I s)) a b := by
  set z := sum_eq_lem_2612 x with h_step_hyp_5108
  set P := ∏ k, z k with h_step_hyp_50862
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with h_log_height_sum_hyp_2
  have matrix_eq_zero_lem_168 : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, matrixDetDef_4 z matrixDetDef_66 (wittSubspaceDef_86 k) = J k := prod_eq_lem_332 z hz
  choose convexMeasureDef_372 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw h_le_hyp_5788 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => wittSubspaceDef_86 (convexMeasureDef_372 v), fun w => wittSubspaceDef_86 (kw w), fun v => by rw [hJ']; exact matrix_eq_zero_lem_168 _,
    fun w => by rw [hJ']; exact matrix_eq_zero_lem_168 _, ?_⟩
  have hfin := fin_place_abs_sum_exists_lem x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), WittSubspaceNs1084.logNorm w =
      ∑ w ∈ S, WittSubspaceNs1084.logNorm w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have h_step_hyp_58940 : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have h_step_hyp_10668 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [h_step_hyp_50862, map_prod]; exact Finset.prod_eq_one fun k _ => h_step_hyp_58940 w hw k
    simp [h_log_height_sum_hyp_2, map_div₀, h_step_hyp_58940 w hw, hwP]
  have h_step_hyp_17320 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (matrix_eq_zero_lem_168 none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have h_step_hyp_242 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (matrix_eq_zero_lem_168 none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have h_card_hyp_38 : J = P⁻¹ • z := funext fun k => by simp [h_log_height_sum_hyp_2, div_eq_inv_mul]
    have h_lt_hyp_1466 : J ≠ 0 := fun h => matrix_eq_zero_lem_168 none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← h_card_hyp_38, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq h_lt_hyp_1466, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (h_step_hyp_17320 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (h_step_hyp_242 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (h_step_hyp_17320 v).ne'), Real.log_prod (fun w _ => (h_step_hyp_242 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra h_step_hyp_60128
      exact hw (h_step_hyp_10668 w h_step_hyp_60128)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ WittSubspaceNs1084.logNorm w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, WittSubspaceNs1084.logNorm w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra h_step_hyp_60128
      exact hw (by simp [h_step_hyp_10668 w h_step_hyp_60128, hc0 w h_step_hyp_60128])
  rw [infPlaceFinPlaceDef_4]
  simp only [hJ', hkv, h_le_hyp_5788]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact log_ne_zero_lem_22 w
  · simp [h_step_hyp_58940 w hw]

theorem log_height_le_lem_96 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end Arithmetic2.PointBounds.CoreArithmeticNs2126
