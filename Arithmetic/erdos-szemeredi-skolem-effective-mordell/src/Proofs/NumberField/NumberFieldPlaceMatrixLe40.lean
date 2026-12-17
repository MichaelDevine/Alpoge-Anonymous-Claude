module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem aux_le_lem_745 {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : |(x i : ℝ)| ≤ aux_sym_7327 x :=
  Finite.le_ciSup_of_le (f := fun j => |(x j : ℝ)|) i le_rfl

private theorem aux_le_lem_9257 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) : 1 ≤ aux_sym_7327 x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x j : ℝ)| := by
    have : (1 : ℤ) ≤ |x j| := Int.one_le_abs hj
    exact_mod_cast this
  exact h1.trans (aux_le_lem_745 x j)

private theorem aux_le_lem_3871 {n : ℕ} {x : Fin n → ℤ} (hx : x ≠ 0) :
    1 ≤ (n : ℝ) * aux_sym_7327 x := by
  obtain ⟨j, _⟩ := Function.ne_iff.mp hx
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne')
  exact one_le_mul_of_one_le_of_one_le hn (aux_le_lem_9257 hx)

private theorem le_of_place_lem_23 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) : 0 ≤ placeISupDef_2 w y :=
  Real.iSup_nonneg fun i => apply_nonneg w (y i)

private theorem le_of_place_lem_122 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) : 0 ≤ placeISupDef v y :=
  Real.iSup_nonneg fun i => apply_nonneg v (y i)

private theorem le_of_place_lem_15 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) :
    1 ≤ placeISupDef_2 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem le_of_place_lem_13 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) :
    1 ≤ placeISupDef v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp)

private theorem le_of_place_lem_109 {m : ℕ} (w : InfinitePlace K) (y : Fin m → K) (i : Fin m) :
    w (y i) ≤ placeISupDef_2 w (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => w ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem le_of_place_lem_58 {m : ℕ} (v : FinitePlace K) (y : Fin m → K) (i : Fin m) :
    v (y i) ≤ placeISupDef v (Fin.cons 1 y : Fin (m + 1) → K) :=
  Finite.le_ciSup_of_le (f := fun j => v ((Fin.cons 1 y : Fin (m + 1) → K) j)) i.succ
    (by rw [Fin.cons_succ])

private theorem sum_le_of_place_lem_2 {n : ℕ} (w : InfinitePlace K) (α : Fin n → K) {x : Fin n → ℤ}
    (hx : x ≠ 0) :
    placeISupDef_2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      (n * aux_sym_7327 x) * placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc := aux_le_lem_3871 hx
  have hM := le_of_place_lem_15 w α
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact one_le_mul_of_one_le_of_one_le hc hM
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    calc w (∑ i, α i * (x i : K)) ≤ ∑ i, w (α i * (x i : K)) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin n, placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) * aux_sym_7327 x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_mul, InfinitePlace.map_intCast, Int.norm_eq_abs]
        exact mul_le_mul (le_of_place_lem_109 w α i) (aux_le_lem_745 x i) (abs_nonneg _)
          (le_of_place_lem_23 _ _)
      _ = (n * aux_sym_7327 x) * placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem sum_le_of_place_lem {n : ℕ} (v : FinitePlace K) (α : Fin n → K) (x : Fin n → ℤ) :
    placeISupDef v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      placeISupDef v (Fin.cons 1 α : Fin (n + 1) → K) := by
  have aux_sym_6589 : IsNonarchimedean (v : K → ℝ) := fun a b => FinitePlace.add_le v a b
  refine ciSup_le fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, map_one]
    exact le_of_place_lem_13 v α
  · simp only [Fin.cons_succ, Matrix.cons_val_fin_one]
    refine (IsNonarchimedean.apply_sum_univ_le aux_sym_6589).trans (Real.iSup_le (fun i => ?_)
      (le_of_place_lem_122 _ _))
    have hxi : v ((x i : ℤ) : K) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a) aux_sym_6589
    rw [map_mul]
    calc v (α i) * v ((x i : ℤ) : K) ≤ v (α i) * 1 :=
          mul_le_mul_of_nonneg_left hxi (apply_nonneg v _)
      _ ≤ placeISupDef v (Fin.cons 1 α : Fin (n + 1) → K) := by
        rw [mul_one]
        exact le_of_place_lem_58 v α i

private theorem place_lem_2 {m : ℕ} (y : Fin m → K) :
    (fun v : FinitePlace K => placeISupDef v (Fin.cons 1 y : Fin (m + 1) → K)).HasFiniteMulSupport := by
  have h : (fun v : FinitePlace K => placeISupDef v (Fin.cons 1 y : Fin (m + 1) → K)) =
      fun v => ⨆ i : Fin (m + 1), max (v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 1 := by
    funext v
    apply le_antisymm
    · exact ciSup_mono (Finite.bddAbove_range _) fun i => le_max_left _ _
    · exact ciSup_le fun i => max_le (Finite.le_ciSup_of_le i le_rfl) (le_of_place_lem_13 v y)
  rw [h]
  refine Function.HasFiniteMulSupport.iSup fun i => ?_
  rcases eq_or_ne ((Fin.cons 1 y : Fin (m + 1) → K) i) 0 with h0 | h0
  · simp only [h0, map_zero]
    have : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    simp only [this]
    exact Function.hasFiniteMulSupport_one
  · exact (FinitePlace.hasFiniteMulSupport h0).max Function.hasFiniteMulSupport_one

private theorem aux_lt_lem_242 {m : ℕ} (y : Fin m → K) :
    0 < auxDef_2074 (Fin.cons 1 y : Fin (m + 1) → K) := by
  unfold auxDef_2074
  refine mul_pos (Finset.prod_pos fun w _ => pow_pos ?_ _) ?_
  · exact lt_of_lt_of_le zero_lt_one (le_of_place_lem_15 w y)
  · exact lt_of_lt_of_le zero_lt_one (one_le_finprod fun v => le_of_place_lem_13 v y)

private theorem finrank_sum_le_lem_6 {n : ℕ} (α : Fin n → K) {x : Fin n → ℤ} (hx : x ≠ 0) :
    auxDef_2074 (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ≤
      ((n : ℝ) * aux_sym_7327 x) ^ Module.finrank ℚ K * auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → K) := by
  have hc : 0 ≤ (n : ℝ) * aux_sym_7327 x := zero_le_one.trans (aux_le_lem_3871 hx)
  unfold auxDef_2074
  have h_step_4221 : (∏ w : InfinitePlace K,
      placeISupDef_2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult) ≤
      ((n : ℝ) * aux_sym_7327 x) ^ Module.finrank ℚ K *
        ∏ w : InfinitePlace K, placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
    calc (∏ w : InfinitePlace K,
          placeISupDef_2 w (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K) ^ w.mult)
        ≤ ∏ w : InfinitePlace K,
          ((n * aux_sym_7327 x) * placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (le_of_place_lem_23 _ _) _)
            (fun w _ => pow_le_pow_left₀ (le_of_place_lem_23 _ _) (sum_le_of_place_lem_2 w α hx) _)
      _ = ((n : ℝ) * aux_sym_7327 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult := by
        rw [Finset.prod_congr rfl fun w _ => mul_pow _ _ _, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hfin : (∏ᶠ v : FinitePlace K,
      placeISupDef v (Fin.cons 1 ![∑ i, α i * (x i : K)] : Fin (1 + 1) → K)) ≤
      ∏ᶠ v : FinitePlace K, placeISupDef v (Fin.cons 1 α : Fin (n + 1) → K) :=
    finprod_le_finprod₀ (place_lem_2 _) (fun v => le_of_place_lem_122 _ _)
      (place_lem_2 _) (fun v => sum_le_of_place_lem v α x)
  calc _ ≤ (((n : ℝ) * aux_sym_7327 x) ^ Module.finrank ℚ K *
          ∏ w : InfinitePlace K, placeISupDef_2 w (Fin.cons 1 α : Fin (n + 1) → K) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, placeISupDef v (Fin.cons 1 α : Fin (n + 1) → K) :=
        mul_le_mul h_step_4221 hfin (finprod_nonneg fun v => le_of_place_lem_122 _ _)
          (mul_nonneg (pow_nonneg hc _)
            (Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 _ _) _))
    _ = _ := by ring

theorem aux_lem_6828 : numberFieldLogSumDef_2 := by
  intro F _ _ n α x hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hc : (0 : ℝ) < n * aux_sym_7327 x := zero_lt_one.trans_le (aux_le_lem_3871 hx)
  have hA := aux_lt_lem_242 (K := F) α
  have hB := aux_lt_lem_242 (K := F) ![∑ i, α i * (x i : F)]
  unfold aux_sym_9179 aux_decl_372
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  calc Real.log (auxDef_2074 (Fin.cons 1 ![∑ i, α i * (x i : F)] : Fin (1 + 1) → F))
      ≤ Real.log (((n : ℝ) * aux_sym_7327 x) ^ Module.finrank ℚ F *
          auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F)) :=
        Real.log_le_log hB (finrank_sum_le_lem_6 α hx)
    _ = Real.log (auxDef_2074 (Fin.cons 1 α : Fin (n + 1) → F)) +
          Real.log ((n : ℝ) * aux_sym_7327 x) * Module.finrank ℚ F := by
        rw [Real.log_mul (pow_ne_zero _ hc.ne') hA.ne', Real.log_pow]
        ring

end aux_sym_5167.AuxNs191.AuxNs380
