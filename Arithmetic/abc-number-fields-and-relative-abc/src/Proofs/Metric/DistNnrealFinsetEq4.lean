import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNnrealNs4
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

lemma aux_eq_lem_5664 (κ : ℝ) (x y : σ × Fin n) : aux_decl_156 σ n κ x y = aux_decl_156 σ n κ y x := by
  unfold aux_decl_156
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma aux_eq_lem_8375 (S : AuxNs1460 d n) (a b : σ × Fin n → ℝ) : aux_decl_973 S a b = aux_decl_973 S b a := by
  unfold aux_decl_973
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [aux_eq_lem_5664]; ring

lemma aux_eq_lem_9904 (S : AuxNs1460 d n) (a b : σ × Fin n → ℝ) :
    aux_decl_973 S (fun x => a x - b x) (fun x => a x - b x) = aux_decl_973 S a a + aux_decl_973 S b b - 2 * aux_decl_973 S a b := by
  have h : aux_decl_973 S (fun x => a x - b x) (fun x => a x - b x) =
      aux_decl_973 S a a - aux_decl_973 S a b - aux_decl_973 S b a + aux_decl_973 S b b := by
    simp only [aux_decl_973, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, aux_eq_lem_8375 S b a]; ring

lemma aux_sym_2604 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : X) : aux_sym_10020.aux_sym_6129 x x = aux_sym_10020.aux_sym_2804 x ^ 2 := by
  unfold aux_sym_10020.aux_sym_6129; rw [dist_self]; ring

theorem aux_sym_1452 : zmodDistNnrealDef_2 := by
  intro A d n S σ _ _ P E a b hP hU
  have aux_sym_5944 := S.aux_sym_9699 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      aux_sym_10020.aux_sym_6129 (S.ζ P E u) (S.ζ P E v) = aux_decl_973 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => aux_sym_5944.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      aux_sym_10020.aux_sym_2804 (S.ζ P E u) ^ 2 = aux_decl_973 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, aux_sym_2604]
  have hs := aux_eq_lem_9904 S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold aux_sym_10020.aux_sym_6129; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold aux_sym_1573; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold aux_sym_1573
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold aux_sym_10020.aux_sym_2804; exact dist_nonneg)]

lemma row (S : AuxNs1460 d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]

lemma aux_sym_2097 (S : AuxNs1460 d n) (c : σ × Fin n → ℝ) :
    aux_decl_973 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.fld_2906
  have step : aux_decl_973 S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold aux_decl_973
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold aux_decl_156
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have h_step_2978 : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 h_step_2978 ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right h_step_2978 hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem aux_sym_9755 : nnrealSumDef_15 := by
  intro A d n S σ _ _ a b
  have key := aux_sym_2097 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.fld_2906; positivity
  unfold aux_sym_1573
  by_cases h0 : 0 ≤ aux_decl_973 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR

theorem aux_lem_11618 : auxDef_4644 := fun _ _ => aux_sym_1452
theorem aux_lem_16702 : auxDef_8726 := fun _ _ => aux_sym_9755

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNnrealNs4
