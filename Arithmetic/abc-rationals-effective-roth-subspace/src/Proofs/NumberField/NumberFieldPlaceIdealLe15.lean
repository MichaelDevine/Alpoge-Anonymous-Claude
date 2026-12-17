import Proofs.NumberField.NumberFieldPlaceFinrank61
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem i_sup_le_lem_18 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem le_of_place_lem_23 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ placeISupDef_2 w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem le_of_place_lem_122 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ placeISupDef v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem le_of_place_lem_117 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    placeISupDef_2 w x ≤ placeISupDef_2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := i_sup_le_lem_18 (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold placeISupDef_2
  simpa only [Fin.cons_succ] using h

theorem le_of_place_lem_88 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    placeISupDef v x ≤ placeISupDef v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := i_sup_le_lem_18 (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold placeISupDef
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem le_of_place_lem_15 (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ placeISupDef_2 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold placeISupDef_2
  simpa only [Fin.cons_zero, map_one] using h

private theorem le_of_place_lem_13 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ placeISupDef v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold placeISupDef
  simpa only [Fin.cons_zero, map_one] using h

theorem place_lem_2 {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => placeISupDef v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v aux_sym_6589 => aux_sym_6589.2
  refine hfin.subset fun v aux_sym_6589 => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply aux_sym_6589
  refine le_antisymm ?_ (le_of_place_lem_13 v x)
  unfold placeISupDef
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem place_prod_le_lem_3 {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, placeISupDef v x ≤ ∏ᶠ v : FinitePlace K, placeISupDef v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => placeISupDef v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => le_of_place_lem_122 v x) (place_lem_2 x)
      fun v => le_of_place_lem_88 v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => le_of_place_lem_13 v x

theorem aux_sym_7498 {n : ℕ} (x : Fin n → K) : 0 ≤ auxDef_2074 x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 w x) _)
    (finprod_nonneg fun v => le_of_place_lem_122 v x)

private theorem aux_le_lem_1062 {n : ℕ} (x : Fin n → K) : 1 ≤ auxDef_2074 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_of_place_lem_15 w x))
    (one_le_finprod fun v => le_of_place_lem_13 v x)

theorem aux_le_lem_5995 {n : ℕ} (x : Fin n → K) : auxDef_2074 x ≤ auxDef_2074 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (le_of_place_lem_23 w x) _)
      fun w _ => pow_le_pow_left₀ (le_of_place_lem_23 w x) (le_of_place_lem_117 w x) _)
    (place_prod_le_lem_3 x) (finprod_nonneg fun v => le_of_place_lem_122 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 w _) _)

private theorem aux_le_lem_3861 {n : ℕ} (l : Fin n → K) : 0 ≤ aux_sym_9179 l :=
  div_nonneg (Real.log_nonneg (aux_le_lem_1062 l)) (Nat.cast_nonneg _)

theorem aux_le_lem_4088 {n : ℕ} (l : Fin n → K) : aux_decl_372 l ≤ aux_sym_9179 l := by
  unfold aux_sym_9179 aux_decl_372
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (aux_sym_7498 l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (aux_le_lem_1062 l)
  · exact Real.log_le_log h (aux_le_lem_5995 l)

theorem aux_lem_21997 : numberFieldPlaceLogDef_7 := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => aux_le_lem_3861 (L r), ?_, ?_,
    fun r => (aux_le_lem_4088 (L r)).trans (by
      unfold aux_sym_2782
      exact le_ciSup (Finite.bddAbove_range fun r => aux_sym_9179 (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end aux_sym_4781.AuxNs4098
