import Proofs.ArtinGalois.SharpFormLogPrimeEq

noncomputable section
namespace Arithmetic2.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace WittSubspaceNs90

private theorem mono_abs_eq_lem_14 (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]

private theorem core_arithmetic_le_lem_5722 (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem core_arithmetic_le_lem_5170 (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem abs_le_lem_1884 (h x : ℕ) : tower h x + 1 ≤ tower h (x + 1) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih =>
    rw [AbcStatement.tower, AbcStatement.tower]
    calc 2 ^ tower h x + 1 ≤ 2 ^ tower h x * 2 := by have := Nat.one_le_two_pow (n := tower h x); omega
      _ = 2 ^ (tower h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem witt_subspace_le_lem_298 (h x : ℕ) : 2 * tower (h + 1) x ≤ tower (h + 1) (x + 1) := by
  rw [AbcStatement.tower, AbcStatement.tower]
  calc 2 * 2 ^ tower h x = 2 ^ (tower h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ tower h (x + 1) := Nat.pow_le_pow_right (by norm_num) (abs_le_lem_1884 h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem witt_subspace_le_lem_756 (n d β : ℕ) : wittSubspaceDef_220 (n + d) β ≤ tower 5 (top n d β) := by
  unfold wittSubspaceDef_220 top
  rw [show (5 : ℕ) = 4 + 1 from rfl, mono_abs_eq_lem_14]
  refine core_arithmetic_le_lem_5722 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = tower 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem witt_subspace_le_lem_454 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem witt_subspace_le_lem_490 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    wittSubspaceDef_220 (n + d) (2 * (g + 1)) ≤ wittSubspaceDef_714 g :=
  (witt_subspace_le_lem_756 n d _).trans (core_arithmetic_le_lem_5722 5 (by have := witt_subspace_le_lem_454 hn hd; omega))

private theorem witt_subspace_le_lem_754 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + wittSubspaceDef_220 (n + d) (2 * (g + 1))) ≤ wittSubspaceDef_714 g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := witt_subspace_le_lem_756 n d (2 * (g + 1))
  rw [← hA] at hT
  have h_step_hyp_47216 : d * (n + 1) ≤ tower 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (core_arithmetic_le_lem_5170 5 A)
  have h4 : 4 * tower 5 A ≤ tower 5 (A + 2) := by
    have h1 := witt_subspace_le_lem_298 4 A
    have h2 := witt_subspace_le_lem_298 4 (A + 1)
    have h3 : 2 * tower 5 A ≤ tower 5 (A + 1) := h1
    have h_eq_hyp_9622 : 2 * tower 5 (A + 1) ≤ tower 5 (A + 2) := h2
    omega
  have hB : tower 5 (A + 2) ≤ wittSubspaceDef_714 g := core_arithmetic_le_lem_5722 5 (witt_subspace_le_lem_454 hn hd)
  set T := tower 5 A
  set S := wittSubspaceDef_220 (n + d) (2 * (g + 1))
  omega

private theorem abelian_heights_le_of_mvpoly_poly_lem_14 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem mvpoly_poly_supp_eq_lem_42 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem mvpoly_poly_supp_le_lem_32 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (abelian_heights_le_of_mvpoly_poly_lem_14) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := abelian_heights_le_of_mvpoly_poly_lem_14 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem mvpoly_poly_tot_deg_le_lem_154 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem mvpoly_poly_sum_prop_lem {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    Bounded2 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(mvpoly_poly_tot_deg_le_lem_154 f).trans (by omega),
    (mvpoly_poly_supp_le_lem_32 f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_poly_sum_ne_zero_lem {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def mvpolyPolySumDef_54 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def coeff_tot_deg_le_of_abs_lem (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - mvpolyPolySumDef_54 n k

private theorem tot_deg_le_lem_76 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : Bounded2 b (coeff_tot_deg_le_of_abs_lem n k) := by
  classical
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolySumDef_54 n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact mvpoly_poly_tot_deg_le_lem_154 _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (mvpolyPolySumDef_54 n k).support, ((mvpolyPolySumDef_54 n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact mvpoly_poly_supp_le_lem_32 _
    | some i => simp [mvpolyPolySumDef_54, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold coeff_tot_deg_le_of_abs_lem
  rw [sub_eq_add_neg]
  refine (abelian_heights_le_of_mvpoly_poly_lem_14 _ _).trans ?_
  rw [mvpoly_poly_supp_eq_lem_42]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def sum_eq_lem_2612 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def wittSubspaceDef_86 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def matrixDetDef_66 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem matrix_det_eq_lem_152 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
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

private theorem prod_eq_lem_332 {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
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

private theorem log_height_eq_zero_lem_4 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have coeff_ne_zero_of_val_lem : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have core_arithmetic_eq_lem_15176 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq coeff_ne_zero_of_val_lem]
  simp [core_arithmetic_eq_lem_15176]

private def IsLogHeightFinrankLogEqZeroPred {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem log_height_finrank_log_le_lem_20 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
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

private theorem log_ne_zero_lem_22 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ WittSubspaceNs1084.logNorm w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem fin_place_abs_sum_exists_lem {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, sum_eq_lem_2612 x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem coeff_eq_of_val_lem {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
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

private theorem log_height_le_lem_96 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem sum_eq_lem_582 {n : ℕ} (k : Option (Fin n)) : contradiction_of_plaquette_and_expander_routing (coeff_tot_deg_le_of_abs_lem n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [contradiction_of_plaquette_and_expander_routing, coeff_tot_deg_le_of_abs_lem, mvpolyPolySumDef_54, map_sum]

private theorem witt_subspace_eq_lem_302 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    Tangent2 (contradiction_of_plaquette_and_expander_routing (coeff_tot_deg_le_of_abs_lem n)) (Sum.elim x (sum_eq_lem_2612 x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => matrixDetDef_66 s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [sum_eq_lem_582, sum_eq_lem_2612, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (sum_eq_lem_2612 x)) (pderiv (Sum.inr j) (contradiction_of_plaquette_and_expander_routing (coeff_tot_deg_le_of_abs_lem n) i))) = 1 := by
      ext i j
      cases i <;> simp [sum_eq_lem_582, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [sum_eq_lem_582, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      matrixDetDef_66, Finset.sum_ite_eq, Finset.filter_eq']

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : Bounded2 e H) (he : e ≤ e') :
    Bounded2 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem exp_le_lem_402 {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (polynomial_rings_le_of_mvpoly_poly_lem_152 : T - N ≤ FS)
    (mvpoly_poly_ideal_exists_lem_42 : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (h_step_hyp_48214 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have diff_on_diff_exists_lem_8 : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with h_step_hyp_17980
  have hα0 : 0 ≤ α := by positivity
  have h_le_hyp_7408 : α * n ≤ 1 / (g + 2) := by
    rw [h_step_hyp_17980, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_le_hyp_848 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_hyp_7408 hY)
  set K : ℝ := d * Real.log (n + 1) + s with h_step_hyp_26958
  have h_log_le_hyp_998 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have h_step_hyp_42054 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have h_mem_hyp_2592 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have coreArithmeticDef_2274 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [coreArithmeticDef_2274]
    exact mul_le_mul_of_nonneg_left h_step_hyp_42054 (by positivity)
  have h_det_mem_hyp : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have h_step_hyp_16280 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [h_step_hyp_26958]; linarith
      _ ≤ c := hC
  rw [mul_add] at h_mem_hyp_2592
  linarith

end WittSubspaceNs90

open WittSubspaceNs90 in
theorem witt_subspace_le_lem_896 : WittSubspaceNs90 := by
  intro _ hD g n hn F _ _ h_eq_hyp_4166 x
  have h_poly_hyp_80 : g + 2 ≤ wittSubspaceDef_714 g := by
    unfold wittSubspaceDef_714
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (core_arithmetic_le_lem_5170 5 _)
  by_cases hz : ∃ k, sum_eq_lem_2612 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize wittSubspaceDef_714 g = c at h_poly_hyp_80
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvpoly_poly_sum_ne_zero_lem id, mvpoly_poly_sum_prop_lem (by omega) id, ?_⟩
      simpa [sum_eq_lem_2612] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, mvpoly_poly_inj_le_lem_8 (by omega) i, by simpa [sum_eq_lem_2612] using hk⟩
  push Not at hz
  clear h_poly_hyp_80
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have h_step_hyp_48214 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (coeff_tot_deg_le_of_abs_lem n) (by simp) (by simp; omega) (tot_deg_le_lem_76 hn2) F
    (Sum.elim x (sum_eq_lem_2612 x)) _ (witt_subspace_eq_lem_302 x)
  clear hD
  rcases hQ with hE | core_arithmetic_eq_lem_7230
  · left
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hE
    exact ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_60686 (witt_subspace_le_lem_490 hn h_eq_hyp_4166), h_step_hyp_45232⟩
  right
  obtain ⟨a, b, ha, hb, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := coeff_eq_of_val_lem x hz
  have mvpoly_poly_ideal_exists_lem_42 := core_arithmetic_eq_lem_7230 (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear core_arithmetic_eq_lem_7230
  change infPlaceFinPlaceDef_4 (matrixDetDef_4 (sum_eq_lem_2612 x) matrixDetDef_66) (fun I s => sum_eq_lem_2612 x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (wittSubspaceDef_220 (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at mvpoly_poly_ideal_exists_lem_42
  have hC := witt_subspace_le_lem_754 hn h_eq_hyp_4166
  generalize wittSubspaceDef_220 (n + finrank ℚ F) (2 * (g + 1)) = s at hC mvpoly_poly_ideal_exists_lem_42
  generalize wittSubspaceDef_714 g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_le_lem_96 x i
  exact exp_le_lem_402 (logHeight_nonneg _) hS1 (log_height_finrank_log_le_lem_20 x) polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 (by exact_mod_cast h_step_hyp_48214)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end Arithmetic2.V.SharpForm
