import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs550

private theorem aux_lem_29836 (h k x : ℕ) : aux_sym_8097 (h + k) x = aux_sym_8097 h (aux_sym_8097 k x) := by
  induction h with
  | zero => simp [aux_sym_4157.aux_sym_8097]
  | succ h ih => rw [Nat.add_right_comm, aux_sym_4157.aux_sym_8097, ih, aux_sym_4157.aux_sym_8097]

private theorem aux_lem_28060 (h : ℕ) : Monotone (aux_sym_8097 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem aux_le_lem_8039 (h x : ℕ) : x ≤ aux_sym_8097 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem aux_le_lem_8200 (h x : ℕ) : aux_sym_8097 h x + 1 ≤ aux_sym_8097 h (x + 1) := by
  induction h with
  | zero => simp [aux_sym_4157.aux_sym_8097]
  | succ h ih =>
    rw [aux_sym_4157.aux_sym_8097, aux_sym_4157.aux_sym_8097]
    calc 2 ^ aux_sym_8097 h x + 1 ≤ 2 ^ aux_sym_8097 h x * 2 := by have := Nat.one_le_two_pow (n := aux_sym_8097 h x); omega
      _ = 2 ^ (aux_sym_8097 h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ aux_sym_8097 h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem aux_le_lem_2459 (h x : ℕ) : 2 * aux_sym_8097 (h + 1) x ≤ aux_sym_8097 (h + 1) (x + 1) := by
  rw [aux_sym_4157.aux_sym_8097, aux_sym_4157.aux_sym_8097]
  calc 2 * 2 ^ aux_sym_8097 h x = 2 ^ (aux_sym_8097 h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ aux_sym_8097 h (x + 1) := Nat.pow_le_pow_right (by norm_num) (aux_le_lem_8200 h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem aux_le_lem_6022 (n d β : ℕ) : auxDef_2572 (n + d) β ≤ aux_sym_8097 5 (top n d β) := by
  unfold auxDef_2572 top
  rw [show (5 : ℕ) = 4 + 1 from rfl, aux_lem_29836]
  refine aux_lem_28060 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = aux_sym_8097 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem aux_le_lem_3707 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem aux_le_lem_3992 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    auxDef_2572 (n + d) (2 * (g + 1)) ≤ auxDef_9291 g :=
  (aux_le_lem_6022 n d _).trans (aux_lem_28060 5 (by have := aux_le_lem_3707 hn hd; omega))

private theorem aux_le_lem_6020 {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + auxDef_2572 (n + d) (2 * (g + 1))) ≤ auxDef_9291 g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := aux_le_lem_6022 n d (2 * (g + 1))
  rw [← hA] at hT
  have h_step_41736 : d * (n + 1) ≤ aux_sym_8097 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (aux_le_lem_8039 5 A)
  have h4 : 4 * aux_sym_8097 5 A ≤ aux_sym_8097 5 (A + 2) := by
    have h1 := aux_le_lem_2459 4 A
    have h2 := aux_le_lem_2459 4 (A + 1)
    have h3 : 2 * aux_sym_8097 5 A ≤ aux_sym_8097 5 (A + 1) := h1
    have h_step_54981 : 2 * aux_sym_8097 5 (A + 1) ≤ aux_sym_8097 5 (A + 2) := h2
    omega
  have hB : aux_sym_8097 5 (A + 2) ≤ auxDef_9291 g := aux_lem_28060 5 (aux_le_lem_3707 hn hd)
  set T := aux_sym_8097 5 A
  set S := auxDef_2572 (n + d) (2 * (g + 1))
  omega

private theorem aux_le_lem_4107 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem eq_of_mvpoly_lem_291 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem mvpoly_coeff_le_lem_9 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (aux_le_lem_4107) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := aux_le_lem_4107 _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem mvpoly_sum_le_lem_11 {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem mvpoly_sum_lem {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    aux_sym_388 b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(mvpoly_sum_le_lem_11 f).trans (by omega),
    (mvpoly_coeff_le_lem_9 f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem mvpoly_lem_226 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : aux_sym_388 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_sum_ne_zero_lem {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def mvpolyDef_186 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def aux_decl_124 (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - mvpolyDef_186 n k

private theorem of_option_lem_27 {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : aux_sym_388 b (aux_decl_124 n k) := by
  classical
  have aux_sym_8921 : (mvpolyDef_186 n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact mvpoly_sum_le_lem_11 _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (mvpolyDef_186 n k).support, ((mvpolyDef_186 n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact mvpoly_coeff_le_lem_9 _
    | some i => simp [mvpolyDef_186, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold aux_decl_124
  rw [sub_eq_add_neg]
  refine (aux_le_lem_4107 _ _).trans ?_
  rw [eq_of_mvpoly_lem_291]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def aux_sym_10853 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def optionDef_8 {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def auxDef_11055 {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem matrix_det_eq_of_option_lem_2 {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (auxDef_11055 s (optionDef_8 k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (auxDef_11055 s (optionDef_8 none t) : F)) = 1 := by
      ext s t
      simp [auxDef_11055, optionDef_8, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (auxDef_11055 s (optionDef_8 (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [auxDef_11055, optionDef_8, Matrix.mul_apply]
        · simp [auxDef_11055, optionDef_8, Matrix.mul_apply, hs]
      · simp [auxDef_11055, optionDef_8, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

private theorem prod_eq_of_option_lem_5 {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : matrixDetDef_2 z auxDef_11055 (optionDef_8 k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => auxDef_11055 s (optionDef_8 k t) / z (optionDef_8 k t)) =
      (Matrix.of fun s t : Fin n => (auxDef_11055 s (optionDef_8 k t) : F)) *
        Matrix.diagonal fun t => (z (optionDef_8 k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [matrixDetDef_2, hM, Matrix.det_mul, matrix_det_eq_of_option_lem_2, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [optionDef_8, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (optionDef_8 (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [optionDef_8]
      · exact Finset.prod_congr rfl fun t ht => by simp [optionDef_8, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

private theorem eq_zero_of_number_field_lem_2 {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have aux_sym_8036 : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have aux_sym_6589 : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq aux_sym_8036]
  simp [aux_sym_6589]

private def optionDef_124 {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem le_of_number_field_lem_73 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (aux_sym_10853 x) := by
  have hA : logHeight (optionDef_124 (F := F) n) = 0 := by
    refine eq_zero_of_number_field_lem_2 _ (fun e => ?_) (0, none) (by simp [optionDef_124])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [optionDef_124, hj]
    · by_cases hj : j = 0
      · simp [optionDef_124, hj]
      · by_cases h : j = i.succ <;> simp [optionDef_124, hj, h]
  have hy : (fun j => ∑ k, optionDef_124 n (j, k) * aux_sym_10853 x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [optionDef_124, aux_sym_10853, Fintype.sum_option]
    | succ i => simp [optionDef_124, aux_sym_10853, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (optionDef_124 (F := F) n) (aux_sym_10853 x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

private theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ AuxNs6103.aux_sym_4393 w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem aux_lem_31825 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, aux_sym_10853 x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem aux_ne_zero_lem_260 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, aux_sym_10853 x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, matrixDetDef_2 (aux_sym_10853 x) auxDef_11055 (a w) ≠ 0) ∧ (∀ w, matrixDetDef_2 (aux_sym_10853 x) auxDef_11055 (b w) ≠ 0) ∧
      logHeight (aux_sym_10853 x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        AuxNs6103.aux_sym_4393 w ≤ aux_sym_5267 (matrixDetDef_2 (aux_sym_10853 x) auxDef_11055) (fun I s => aux_sym_10853 x (I s)) a b := by
  set z := aux_sym_10853 x with h_step_4499
  set P := ∏ k, z k with h_step_45036
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with h_step_5234
  have aux_sym_5952 : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, matrixDetDef_2 z auxDef_11055 (optionDef_8 k) = J k := prod_eq_of_option_lem_5 z hz
  choose aux_sym_4640 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw h_step_20801 using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => optionDef_8 (aux_sym_4640 v), fun w => optionDef_8 (kw w), fun v => by rw [hJ']; exact aux_sym_5952 _,
    fun w => by rw [hJ']; exact aux_sym_5952 _, ?_⟩
  have hfin := aux_lem_31825 x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), AuxNs6103.aux_sym_4393 w =
      ∑ w ∈ S, AuxNs6103.aux_sym_4393 w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have h_step_52168 : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have h_step_9378 : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [h_step_45036, map_prod]; exact Finset.prod_eq_one fun k _ => h_step_52168 w hw k
    simp [h_step_5234, map_div₀, h_step_52168 w hw, hwP]
  have h_step_15287 : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (aux_sym_5952 none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have h_step_190 : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (aux_sym_5952 none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have h_step_15536 : J = P⁻¹ • z := funext fun k => by simp [h_step_5234, div_eq_inv_mul]
    have h_step_35628 : J ≠ 0 := fun h => aux_sym_5952 none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← h_step_15536, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq h_step_35628, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (h_step_15287 v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (h_step_190 w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (h_step_15287 v).ne'), Real.log_prod (fun w _ => (h_step_190 w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra h_step_53232
      exact hw (h_step_9378 w h_step_53232)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ AuxNs6103.aux_sym_4393 w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, AuxNs6103.aux_sym_4393 w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra h_step_53232
      exact hw (by simp [h_step_9378 w h_step_53232, hc0 w h_step_53232])
  rw [aux_sym_5267]
  simp only [hJ', hkv, h_step_20801]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact aux_le_lem_7951 w
  · simp [h_step_52168 w hw]

private theorem le_of_number_field_lem_85 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem sum_of_option_lem {n : ℕ} (k : Option (Fin n)) : aux_sym_100 (aux_decl_124 n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [aux_sym_100, aux_decl_124, mvpolyDef_186, map_sum]

private theorem aux_eq_lem_1628 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    AuxNs332 (aux_sym_100 (aux_decl_124 n)) (Sum.elim x (aux_sym_10853 x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => auxDef_11055 s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [sum_of_option_lem, aux_sym_10853, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (aux_sym_10853 x)) (pderiv (Sum.inr j) (aux_sym_100 (aux_decl_124 n) i))) = 1 := by
      ext i j
      cases i <;> simp [sum_of_option_lem, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [sum_of_option_lem, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      auxDef_11055, Finset.sum_ite_eq, Finset.filter_eq']

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : aux_sym_388 e H) (he : e ≤ e') :
    aux_sym_388 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem aux_lem_19674 {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (aux_sym_8976 : T - N ≤ FS)
    (aux_sym_10764 : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (h_step_42655 : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have aux_sym_5417 : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with h_step_15877
  have hα0 : 0 ≤ α := by positivity
  have h_step_26521 : α * n ≤ 1 / (g + 2) := by
    rw [h_step_15877, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h_step_3023 : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h_step_26521 hY)
  set K : ℝ := d * Real.log (n + 1) + s with h_step_23840
  have h_step_46413 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have h_step_37091 : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have h_step_33477 : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have aux_sym_8526 : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [aux_sym_8526]
    exact mul_le_mul_of_nonneg_left h_step_37091 (by positivity)
  have h_step_2288 : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have h_step_14340 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [h_step_23840]; linarith
      _ ≤ c := hC
  rw [mul_add] at h_step_33477
  linarith

end AuxNs550

open AuxNs550 in
theorem aux_sym_7226 : AuxNs550 := by
  intro _ hD g n hn F _ _ h_step_23571 x
  have h_step_46364 : g + 2 ≤ auxDef_9291 g := by
    unfold auxDef_9291
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (aux_le_lem_8039 5 _)
  by_cases hz : ∃ k, aux_sym_10853 x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize auxDef_9291 g = c at h_step_46364
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvpoly_sum_ne_zero_lem id, mvpoly_sum_lem (by omega) id, ?_⟩
      simpa [aux_sym_10853] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, mvpoly_lem_226 (by omega) i, by simpa [aux_sym_10853] using hk⟩
  push Not at hz
  clear h_step_46364
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have h_step_42655 : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (aux_decl_124 n) (by simp) (by simp; omega) (of_option_lem_27 hn2) F
    (Sum.elim x (aux_sym_10853 x)) _ (aux_eq_lem_1628 x)
  clear hD
  rcases hQ with hE | aux_sym_3246
  · left
    obtain ⟨H, h_step_8519, h_step_53716, h_step_39941⟩ := hE
    exact ⟨H, h_step_8519, aux_sym_6714 h_step_53716 (aux_le_lem_3992 hn h_step_23571), h_step_39941⟩
  right
  obtain ⟨a, b, ha, hb, aux_sym_8976⟩ := aux_ne_zero_lem_260 x hz
  have aux_sym_10764 := aux_sym_3246 (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear aux_sym_3246
  change aux_sym_5267 (matrixDetDef_2 (aux_sym_10853 x) auxDef_11055) (fun I s => aux_sym_10853 x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (auxDef_2572 (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at aux_sym_10764
  have hC := aux_le_lem_6020 hn h_step_23571
  generalize auxDef_2572 (n + finrank ℚ F) (2 * (g + 1)) = s at hC aux_sym_10764
  generalize auxDef_9291 g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le_of_number_field_lem_85 x i
  exact aux_lem_19674 (logHeight_nonneg _) hS1 (le_of_number_field_lem_73 x) aux_sym_8976 aux_sym_10764 (by exact_mod_cast h_step_42655)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end aux_sym_5167.V.AuxNs1303
