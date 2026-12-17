import Proofs.Matrix.MatrixDetComplex20
import Proofs.Calculus.ComplexDerivDist2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.E
open aux_sym_9078 Matrix Complex Filter Topology aux_sym_3620.P Finset
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ} {v : complexDef_360 g}

def aux_sym_2730 (L : ℝ) (a : Fin g → ℝ) (n : Fin g → ℤ) (i j : Fin g) : ℝ := (a i + L * n i) * (a j + L * n j) - a i * a j

theorem aux_sym_110 (aux_sym_6589 : v ∈ aux_sym_6687 g) {L : ℝ} (hL : (aux_sym_6 g : ℝ) ^ 4 ≤ L) {a : Fin g → ℝ} (ha : ∀ j, |a j| ≤ 3) (n : Fin g → ℤ) :
    ∃ Z : ℝ, (n ≠ 0 → L ≤ Z) ∧ ∑ i, |(n i : ℝ)| ≤ Z ∧ (∀ j, L * |(n j : ℝ)| * aux_sym_6666 v j j ^ 2 ≤ Z ^ 3) ∧
      13 * Z ≤ ∑ i, ∑ j, aux_sym_2730 L a n i j * aux_sym_6666 v i j ∧ ∀ i j, aux_sym_6 g ^ 2 * |aux_sym_2730 L a n i j| ≤ L ^ 2 * Z ∧
        aux_sym_6 g ^ 2 * (|aux_sym_2730 L a n i j| * min (aux_sym_6666 v i i) (aux_sym_6666 v j j) ^ 2) ≤ Z ^ 5 := by
  obtain ⟨aux_sym_5277, h_step_53381⟩ := aux_le_lem_5009 g
  have yp := aux_lt_lem_600 aux_sym_6589
  have aux_sym_7479 : ∀ i j, aux_sym_6666 v i j = aux_sym_6666 v j i := fun i j => congrArg im (aux_eq_lem_7464 v i j)
  have hq : ∑ i, aux_sym_6666 v i i * (n i : ℝ) ^ 2 ≤ aux_sym_6 g * ∑ i, (n i : ℝ) * ∑ j, aux_sym_6666 v i j * n j := by
    by_cases h : (fun i => (n i : ℝ)) = 0
    · simp [show ∀ i, (n i : ℝ) = 0 from congrFun h]
    · exact (aux_sym_6589.2.2.1 _ h).le
  obtain ⟨h1, h2, -⟩ := aux_sym_6589
  generalize (aux_sym_6 g : ℝ) = ν at *
  generalize aux_sym_6666 v = y at *
  have h_step_55506 : 65536 * ν ≤ ν ^ 2 := by nlinarith
  have h_step_26575 : 7 * ν ^ 2 ≤ L := le_trans (by nlinarith) hL
  have L1 : 1 ≤ L := by linarith
  have n1 : ∀ i, |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := fun i => by
    have := Int.le_self_sq |n i|
    rw [sq_abs] at this
    exact_mod_cast this
  have aux_sym_6544 : ∀ i, (n i : ℝ) ^ 2 ≤ ν * y i i * (n i : ℝ) ^ 2 := fun i => le_mul_of_one_le_left (sq_nonneg _) (h1 i).le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ν * y i i * (n i : ℝ) ^ 2 := ⟨_, rfl⟩
  have aux_sym_1186 : ∀ i, ν * y i i * (n i : ℝ) ^ 2 ≤ S := fun i =>
    hS ▸ single_le_sum (fun i _ => (sq_nonneg _).trans (aux_sym_6544 i)) (mem_univ i)
  have aux_sym_9071 : ∑ i, |(n i : ℝ)| ≤ S := hS ▸ sum_le_sum fun i _ => (n1 i).trans (aux_sym_6544 i)
  have S0 : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans aux_sym_9071
  have aux_sym_7072 : S ≤ L * S := le_mul_of_one_le_left S0 L1
  have aux_sym_9878 : ∀ i, n i ≠ 0 → L ≤ L * S ∧ y i i ≤ L * S := fun i h => by
    have : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := le_trans (by exact_mod_cast Int.one_le_abs h) (n1 i)
    have b := (le_mul_of_one_le_right (by linarith [h1 i]) this).trans (aux_sym_1186 i)
    exact ⟨le_mul_of_one_le_right (by linarith) ((h1 i).le.trans b), by nlinarith [yp i]⟩
  have aux_sym_6223 : ∀ i, |(n i : ℝ)| ≤ S := fun i => ((n1 i).trans (aux_sym_6544 i)).trans (aux_sym_1186 i)
  have c1 : ∀ i j, |a i * n j| ≤ 3 * (n j : ℝ) ^ 2 := fun i j =>
    (abs_mul _ _).le.trans (mul_le_mul (ha i) (n1 j) (abs_nonneg _) (by norm_num))
  have aux_sym_5336 : ∀ i j, ν ^ 2 * |aux_sym_2730 L a n i j| ≤ L ^ 2 * (L * S) := fun i j => by
    have aux_sym_8407 := (aux_sym_6544 i).trans (aux_sym_1186 i)
    have aux_sym_6691 := (aux_sym_6544 j).trans (aux_sym_1186 j)
    have aux_sym_5404 : |(n i : ℝ) * n j| ≤ S := abs_le.2 ⟨by nlinarith [sq_nonneg ((n i : ℝ) + n j)],
      by nlinarith [sq_nonneg ((n i : ℝ) - n j)]⟩
    have aux_sym_9087 : |L * ((n i : ℝ) * n j) + a i * n j + a j * n i| ≤ 7 * (L * S) := (abs_add_three _ _ _).trans (by
      rw [abs_mul L, abs_of_nonneg (by linarith : 0 ≤ L)]
      linarith [c1 i j, c1 j i, mul_le_mul_of_nonneg_left aux_sym_5404 (by linarith : 0 ≤ L)])
    rw [show aux_sym_2730 L a n i j = L * (L * ((n i : ℝ) * n j) + a i * n j + a j * n i) by unfold aux_sym_2730; ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ L)]
    calc _ ≤ ν ^ 2 * (L * (7 * (L * S))) := by gcongr
      _ = 7 * ν ^ 2 * (L * (L * S)) := by ring
      _ ≤ L * (L * (L * S)) := by gcongr
      _ = _ := by ring
  refine ⟨L * S, fun h => (Function.ne_iff.1 h).elim fun i h => (aux_sym_9878 i h).1, aux_sym_9071.trans aux_sym_7072, fun j => ?_, ?_,
    fun i j => ⟨aux_sym_5336 i j, ?_⟩⟩
  · by_cases h : n j = 0
    · simp only [h, Int.cast_zero, abs_zero, mul_zero, zero_mul]; positivity
    · rw [pow_succ' _ 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (aux_sym_6223 j) (by linarith)) (pow_le_pow_left₀ (yp j).le (aux_sym_9878 j h).2 2)
        (sq_nonneg _) (by positivity)
  · have c2 : ∀ i j, -(3 * (ν * y j j * (n j : ℝ) ^ 2)) ≤ a i * n j * y j i := fun i j => neg_le_of_abs_le
      ((abs_mul _ _).le.trans ((mul_le_mul (c1 i j) (h2 j i).le (abs_nonneg _) (by positivity)).trans_eq (by ring)))
    obtain ⟨s, c2, hs⟩ : ∃ s : Fin g → ℝ, (∀ i j, -(3 * s j) ≤ a i * n j * y j i) ∧ ∑ i, s i = S := ⟨_, c2, hS.symm⟩
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum (f := fun j => L * (L * (n i * (y i j * n j)) -
      3 * s j - 3 * s i)) fun j _ => ?_)
    · simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
      simp only [mul_assoc, ← mul_sum] at hS
      generalize ∑ i, (n i : ℝ) * ∑ j, y i j * n j = Q at *
      have aux_sym_1323 : S ≤ ν ^ 2 * Q := hS ▸ (mul_le_mul_of_nonneg_left hq (by linarith)).trans_eq (by ring)
      have aux_sym_1492 : 0 ≤ Q := nonneg_of_mul_nonneg_right (S0.trans aux_sym_1323) (by positivity)
      have aux_sym_4257 : ν ^ 2 * S ≤ L * Q := (mul_le_mul_of_nonneg_left aux_sym_1323 (sq_nonneg ν)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hL aux_sym_1492))
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h_step_55506 S0, mul_le_mul_of_nonneg_right h_step_53381 S0, mul_le_mul_of_nonneg_right aux_sym_5277 S0]
    · rw [show aux_sym_2730 L a n i j * y i j = L * (L * (n i * (y i j * n j)) + a i * n j * y i j + a j * n i * y i j) by
        unfold aux_sym_2730; ring]
      exact mul_le_mul_of_nonneg_left (by linarith [aux_sym_7479 i j ▸ c2 i j, c2 j i]) (by linarith)
  · by_cases h : n i = 0 ∧ n j = 0
    · simp only [aux_sym_2730, h.1, h.2, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero, zero_mul]; positivity
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ : L ≤ L * S ∧ min (y i i) (y j j) ≤ L * S := (not_and_or.1 h).elim
      (fun h => (aux_sym_9878 i h).imp_right (min_le_left _ _).trans) fun h => (aux_sym_9878 j h).imp_right (min_le_right _ _).trans
    have aux_sym_5404 := (lt_min (yp i) (yp j)).le
    calc _ = ν ^ 2 * |aux_sym_2730 L a n i j| * min (y i i) (y j j) ^ 2 := by ring
      _ ≤ L ^ 2 * (L * S) * (L * S) ^ 2 := mul_le_mul (aux_sym_5336 i j) (pow_le_pow_left₀ aux_sym_5404 aux_sym_6691 2) (sq_nonneg _) (by positivity)
      _ ≤ (L * S) ^ 2 * (L * S) * (L * S) ^ 2 := by gcongr
      _ = _ := by ring

theorem aux_sym_3431 (g : ℕ) : ∃ (Φ : (Fin g → ℤ) → ℝ) (s : ℝ), HasSum Φ s ∧ s ≤ 4 ^ g ∧
    ∀ n, (Real.exp (∑ i, |(n i : ℝ)|))⁻¹ ≤ Φ n := by
  classical
  have h : HasSum (fun k : ℤ => (1 / 2 : ℝ) ^ k.natAbs) (2 + 2 * (1 / 2)) :=
    HasSum.of_nat_of_neg_add_one hasSum_geometric_two (hasSum_geometric_two.mul_right (1 / 2))
  have p : ∀ n : Fin g → ℤ, 0 ≤ ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs := fun n => by positivity
  have b : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, (1 / 2 : ℝ) ^ (n i).natAbs ≤ 4 ^ g := fun s =>
    (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => s.image (· i))
      (fun n hn => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hn) fun n _ _ => p n).trans
      ((prod_univ_sum _ fun _ (k : ℤ) => (1 / 2 : ℝ) ^ k.natAbs).ge.trans ((Finset.prod_le_prod₀ (g := fun _ => 4)
        (fun _ _ => by positivity) fun _ _ => (sum_le_hasSum _ (fun _ _ => by positivity) h).trans (by norm_num)).trans_eq
          (by simp)))
  refine ⟨_, _, (summable_of_sum_le p b).hasSum, Real.tsum_le_of_sum_le p b, fun n => ?_⟩
  rw [Real.exp_sum, ← prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Real.exp_one_pow, ← inv_pow, one_div]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])) _

theorem norm_prod_le_of_complex_lem_6 {f : Fin g → ℂ} {w : Fin g → ℝ} {E : ℝ} (h : ∀ j, ‖f j‖ ≤ w j * E) (l : List (Fin g)) :
    ‖(l.map f).prod‖ ≤ (l.map w).prod * E ^ l.length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (norm_mul_le_of_le (h j) ih).trans_eq (by ring)

theorem aux_lem_2860 : auxDef_12116 := by
  intro g Λ a b l hΛ ha hl v aux_sym_6589
  classical
  obtain ⟨aux_sym_5277, h_step_53381⟩ := aux_le_lem_5009 g
  have hL : (aux_sym_6 g : ℝ) ^ 4 ≤ Λ := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans
    (show (aux_sym_6 g : ℝ) ^ 16 ≤ Λ by exact_mod_cast (aux_le_lem_3671 g).2.2.2.trans hΛ)
  have L2 : 2 * (aux_sym_6 g : ℝ) ≤ Λ := le_trans (by nlinarith) ((pow_le_pow_right₀ (by linarith) (show 2 ≤ 4 by norm_num)).trans hL)
  have h_step_43083 : (0 : ℝ) < Λ := by linarith
  choose p hp _ using aux_eq_lem_14974 (g := g)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin g → ℤ) → complexDef_360 g →L[ℂ] ℂ, ∀ n u, ℓ n u = Real.pi * I * ∑ i, ∑ j, aux_sym_2730 Λ a n i j * sym u i j :=
    ⟨fun n => (Real.pi * I : ℂ) • ∑ i, ∑ j, (aux_sym_2730 Λ a n i j : ℂ) • ContinuousLinearMap.proj (p i j),
      fun n u => by simp [fun i j => (hp i j u).1]⟩
  obtain ⟨c, hc⟩ : ∃ c : (Fin g → ℤ) → ℂ, ∀ n, c n = (l.map fun j => (Λ * n j : ℂ)).prod *
    exp ((2 * Real.pi * ∑ j, Λ * n j * b j : ℝ) * I) := ⟨_, fun _ => rfl⟩
  have e : ∀ u, aux_sym_10448 Λ a b (fun u => (l.map fun j => u j - a j).prod) u / ex ((fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ
      (fun j => (a j : ℂ)) / 2 + ∑ j, (a j : ℂ) * b j) = ∑' n, c n * exp (ℓ n u) := fun u => by
    rw [aux_sym_10448, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    have e1 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j + Λ * n j : ℂ)) -
        (fun j => (a j : ℂ)) ⬝ᵥ sym u *ᵥ (fun j => (a j : ℂ)) = ∑ i, ∑ j, aux_sym_2730 Λ a n i j * sym u i j := by
      simp only [dotProduct, mulVec, mul_sum, ← sum_sub_distrib, aux_sym_2730]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by push_cast; ring
    have e2 : (fun j => (a j + Λ * n j : ℂ)) ⬝ᵥ (fun j => (b j : ℂ)) = ∑ j, (a j : ℂ) * b j + ∑ j, (Λ * n j * b j : ℂ) := by
      simp only [dotProduct, add_mul, sum_add_distrib]
    simp only [add_sub_cancel_left, ex, hc, hℓ]
    rw [mul_div_assoc, ← Complex.exp_sub, mul_assoc (List.prod _), ← Complex.exp_add, ← e1, e2]
    congr 2
    push_cast
    ring
  simp only [e]
  have aux_sym_5737 : 0 ≤ (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod := List.prod_nonneg (by
    simp only [List.forall_mem_map]; intros; positivity)
  obtain ⟨Φ, s, hΦ, hs, hn⟩ := aux_sym_3431 g
  have aux_sym_1545 : ∀ n u (t : ℝ), 0 ≤ t → (∀ i j, aux_sym_6 g ^ 2 * (|aux_sym_2730 Λ a n i j| * ‖sym u i j‖) ≤ t) → ‖ℓ n u‖ ≤ t := fun n u t t0 h => by
    rw [hℓ, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine (mul_le_mul Real.pi_le_four (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le (n := fun _ => t / aux_sym_6 g ^ 2) _
      fun j _ => (le_div_iff₀' (by positivity)).2 (by rw [norm_mul, norm_real]; exact h i j)) (norm_nonneg _)
      (by norm_num)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, ← mul_div_assoc, div_le_iff₀' (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by positivity) h_step_53381 2]) t0
  have T : ∀ n, ∃ E, 1 ≤ E ∧ Real.exp ((Λ ^ 2 : ℝ)⁻¹ * ‖ℓ n‖) ≤ E ∧ (∀ Δ, ‖ℓ n Δ‖ ≤ E * aux_sym_9502 v Δ) ∧ ∀ t : ℝ, 0 ≤ t → (n = 0 → t = 0) →
      t ≤ Λ → ‖c n‖ * Real.exp (ℓ n v).re * E ≤ (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod * (Real.exp t)⁻¹ * Φ n := fun n => by
    obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ := aux_sym_110 aux_sym_6589 hL ha n
    have aux_sym_8455 : 0 ≤ Z := (sum_nonneg fun _ _ => abs_nonneg _).trans aux_sym_619
    have aux_sym_10280 := Real.one_le_exp aux_sym_8455
    have E2 : Z ≤ Real.exp Z := by linarith [Real.add_one_le_exp Z]
    refine ⟨Real.exp Z ^ 5, one_le_pow₀ aux_sym_10280, (Real.exp_le_exp.2 ((inv_mul_le_iff₀ (by positivity)).2
      ((ℓ n).opNorm_le_bound (by positivity) fun u => aux_sym_1545 n u _ (by positivity) fun i j => (mul_assoc _ _ _).ge.trans
        (mul_le_mul (h_step_14060 i j).1 ((hp i j u).1.symm ▸ norm_le_pi_norm u _) (norm_nonneg _) (by positivity))))).trans
      (le_self_pow₀ aux_sym_10280 (by norm_num)), fun Δ => aux_sym_1545 n Δ _ (mul_nonneg (by positivity) (aux_le_lem_1545 v Δ)) fun i j => ?_,
      fun t t0 t1 t2 => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right ((h_step_14060 i j).2.trans (pow_le_pow_left₀ aux_sym_8455 E2 5)) (aux_le_lem_1545 v Δ))
      rw [mul_assoc, mul_assoc]
      gcongr
      exact aux_lem_19690 aux_sym_6589 Δ i j
    have u1 : ‖c n‖ ≤ (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 := by
      rw [hc, norm_mul, norm_exp_ofReal_mul_I, mul_one]
      refine (norm_prod_le_of_complex_lem_6 (fun j => (le_inv_mul_iff₀' (pow_pos (aux_lt_lem_600 aux_sym_6589 j) 2)).2 ?_) l).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ aux_sym_10280) hl) aux_sym_5737)
      rw [norm_mul, norm_natCast, norm_intCast]
      exact (aux_sym_2634 j).trans (pow_le_pow_left₀ aux_sym_8455 E2 3)
    have aux_sym_8753 : Real.exp (ℓ n v).re ≤ (Real.exp Z ^ 13)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp, hℓ, mul_assoc, re_ofReal_mul, I_mul_re]
      simp only [im_sum, im_ofReal_mul]
      change Real.pi * -∑ i, ∑ j, aux_sym_2730 Λ a n i j * aux_sym_6666 v i j ≤ -(13 * Z)
      nlinarith [Real.pi_gt_three]
    have aux_sym_10939 : (Real.exp Z)⁻¹ ≤ (Real.exp t)⁻¹ := inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.2
      (if h : n = 0 then (t1 h).le.trans aux_sym_8455 else t2.trans (aux_sym_7014 h)))
    calc _ ≤ (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod * (Real.exp Z ^ 3) ^ 2 * (Real.exp Z ^ 13)⁻¹ * Real.exp Z ^ 5 := by gcongr
      _ = (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod * (Real.exp Z)⁻¹ * (Real.exp Z)⁻¹ := by field_simp
      _ ≤ _ := by
        gcongr
        exact (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.2 aux_sym_619)).trans (hn n)
  choose E t1 t2 aux_sym_9222 aux_sym_8421 using T
  generalize (l.map fun j => (aux_sym_6666 v j j ^ 2)⁻¹).prod = W at *
  have aux_sym_7933 : ∀ u, ℓ 0 u = 0 := fun u => by simp [hℓ, aux_sym_2730]
  have fin : W * (Real.exp Λ)⁻¹ * s ≤ W / Λ := by
    rw [mul_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (Real.exp_pos _)).2 ((le_mul_inv_iff₀ h_step_43083).2 ?_)) aux_sym_5737
    have : (4 : ℝ) ^ g ≤ aux_sym_6 g := by exact_mod_cast (aux_le_lem_3671 g).2.1
    nlinarith [Real.quadratic_le_exp_of_nonneg h_step_43083.le, mul_le_mul_of_nonneg_right (hs.trans this) h_step_43083.le,
      mul_le_mul_of_nonneg_right L2 h_step_43083.le]
  have P0 : ∀ n, 0 ≤ W * (Real.exp Λ)⁻¹ * Φ n := fun n => mul_nonneg (by positivity) (le_trans (by positivity) (hn n))
  have aux_sym_4826 : ∀ n, ‖c n * exp (ℓ n v)‖ ≤ ‖c n‖ * Real.exp (ℓ n v).re * E n := fun n => by
    rw [norm_mul, norm_exp]; exact le_mul_of_one_le_right (by positivity) (t1 n)
  have aux_sym_9739 := fun n => aux_sym_8421 n 0 le_rfl (fun _ => rfl) h_step_43083.le
  obtain ⟨m1, aux_sym_1112⟩ := aux_sym_9078.aux_sym_5475.aux_lem_7513 _ _ c ℓ v ((Λ ^ 2 : ℝ)⁻¹) (by positivity) (.of_nonneg_of_le (fun _ => by positivity)
    (fun n => le_trans (by rw [Real.exp_add, ← mul_assoc]; gcongr; exact t2 n) (aux_sym_9739 n)) (hΦ.summable.mul_left _))
  refine ⟨m1.sub analyticAt_const, ?_, fun Δ => ?_⟩
  · rw [(Summable.of_norm_bounded (hΦ.summable.mul_left _) fun n => (aux_sym_4826 n).trans (aux_sym_9739 n)).tsum_eq_add_tsum_ite 0,
      show c 0 * exp (ℓ 0 v) = if l = [] then 1 else 0 by rw [hc, aux_sym_7933]; cases l <;> simp, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (hΦ.mul_left _) fun n => ?_).trans fin
    split_ifs with h
    exacts [norm_zero.le.trans (P0 n), (aux_sym_4826 n).trans (aux_sym_8421 n Λ h_step_43083.le (fun e => absurd e h) le_rfl)]
  · rw [fderiv_sub_const]
    refine ((aux_sym_1112 Δ).norm_le_of_bounded ((hΦ.mul_left _).mul_right (aux_sym_9502 v Δ)) fun n => ?_).trans
      (mul_le_mul_of_nonneg_right fin (aux_le_lem_1545 v Δ))
    by_cases h : n = 0
    · rw [h, aux_sym_7933, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (P0 0) (aux_le_lem_1545 v Δ)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (aux_sym_8421 n Λ h_step_43083.le (fun e => absurd e h) le_rfl) (aux_le_lem_1545 v Δ))
      rw [mul_right_comm, norm_mul, norm_mul, norm_exp, mul_assoc _ (E n)]
      exact mul_le_mul_of_nonneg_left (aux_sym_9222 n Δ) (by positivity)

end aux_sym_3620.E
