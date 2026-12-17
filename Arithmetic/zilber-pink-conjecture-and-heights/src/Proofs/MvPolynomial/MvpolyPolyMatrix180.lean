import Proofs.Matrix.MatrixComplexAnalytic11

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_8252
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def aux_sym_178 (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def aux_sym_9597 (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem aux_lt_lem_848 : 0 < aux_sym_9597 R z := Real.exp_pos _
theorem aux_le_lem_8749 (c : z ∈ U a) : 0 ≤ aux_sym_178 z := sum_nonneg fun j _ => by linarith [c j]
theorem exp_le_lem_194 (b : aux_sym_6058 R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * aux_sym_178 z) * Real.exp (2 * aux_sym_178 z) * Real.exp (2 * aux_sym_178 z) ≤ X * aux_sym_9597 R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = aux_sym_178 z - a := by simp [aux_sym_178, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y aux_lt_lem_848.le)
  rw [aux_sym_9597, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := aux_le_lem_8749 c
  have p2 : 3 * (R * aux_sym_178 z) ≤ π * (R * aux_sym_178 z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem norm_prod_eq_lem_3 : ‖∏ j, (aux_sym_2758 z j)⁻¹ ^ R‖ = aux_sym_9597 R z := by
  simp only [norm_prod, norm_pow, aux_sym_2758, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, aux_sym_9597, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem prod_eq_lem_109 : (∏ j, aux_sym_2758 z j ^ R) * ∏ j, (aux_sym_2758 z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, aux_sym_2758, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem aux_eq_lem_11634 (j : Fin a) : aux_sym_2758 (z + Pi.single j 1) = aux_sym_2758 z := funext fun l => by
  rw [aux_sym_2758, aux_sym_2758, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem aux_sym_9366 {n : ℕ} {Θ : V a → aux_sym_9930 n} {N : Fin a → aux_sym_9930 n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = aux_sym_2678 (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ aux_sym_120 (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = aux_sym_2678 (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← aux_sym_8521, zero_add]
  simp only [aux_sym_120, this, aux_sym_2678, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem aux_eq_lem_16482 : wt (2 * R) ∅ z = aux_sym_9597 R z * aux_sym_9597 R z := by rw [aux_sym_9597, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem norm_prod_le_of_complex_lem_4 {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, aux_sym_2758 z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (aux_sym_2758 z j)⁻¹ ^ R - u‖ ≤ δ * aux_sym_9597 R z := by
  rw [← norm_prod_eq_lem_3, ← one_mul u, ← prod_eq_lem_109 (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (aux_sym_647 : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have aux_sym_3129 : (2 : ℝ) ≤ X := by exact_mod_cast x
  have h_step_28263 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have aux_sym_9215 : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast aux_sym_647
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 aux_sym_9215

theorem aux_sym_4440 (one : aux_sym_605) (aux_sym_7138 : AuxNs3054) : auxDef_9806 := by
  intro R a n q m f G G' T b M aux_sym_4826 aux_sym_4960 co
  obtain ⟨p, dp, aux_sym_6979, aux_sym_2701⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929⟩ := aux_sym_373 b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have aux_sym_2140 : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, aux_sym_10106⟩ := aux_sym_153 b hn (N := fun j => T j - 1) (fun j => ⟨(M.aux_sym_3790 j).1, fun l =>
    (((M.aux_sym_3790 j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.aux_sym_3790 j).2.2 i k, aux_lem_5066 i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 aux_sym_10106
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, aux_sym_2678]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → aux_sym_5701 (X * Real.exp (2 * aux_sym_178 z)) (Θ w) := fun z c y w e =>
    (aux_sym_10106 w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9368) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * aux_sym_178 z) := fun z c => Real.one_le_exp (by linarith [aux_le_lem_8749 c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.aux_sym_5201 z c).2 j).2]
  have aux_sym_3991 : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have aux_sym_9404 : ∀ z ∈ U a, aux_sym_5701 (X ^ 4 * aux_sym_9597 R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := aux_sym_27 (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show aux_sym_9597 R z = aux_sym_9597 R w by simp only [aux_sym_9597, e]]
    refine (aux_sym_5701.mul (c := R * Real.exp (R * aux_sym_178 w)) (fun k i => (M.aux_sym_8744 w u y i k).2) (tb w u (aux_sym_3991 y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * aux_sym_178 w) * Real.exp (2 * aux_sym_178 w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * aux_sym_178 w) * Real.exp (2 * aux_sym_178 w) * Real.exp (2 * aux_sym_178 w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * aux_sym_9597 R w) := mul_le_mul_of_nonneg_left (exp_le_lem_194 b ha aux_sym_9616 u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → aux_sym_5701 (X ^ 6 * aux_sym_9597 R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := aux_sym_27 (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.aux_sym_5201 z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : aux_sym_178 w = aux_sym_178 z := by simp only [aux_sym_178, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (aux_sym_3991 y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * aux_sym_178 w)) (fun i k => (M.aux_sym_8744 w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * aux_sym_178 z) * Real.exp (2 * aux_sym_178 z) * Real.exp (2 * aux_sym_178 z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * aux_sym_9597 R z) := mul_le_mul (by gcongr) (exp_le_lem_194 b ha aux_sym_9616 c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, aux_sym_2758 z j ^ R) z := (aux_sym_360.aux_decl_100 univ fun j _ => (co j).2.1.pow R).aux_sym_5420 aux_lem_4326 aux_sym_4826.1
  choose P aux_sym_2935 aux_sym_2418 using fun (t : Fin q) (k : Fin n) => aux_sym_7138 a L (fun z => (∏ j, aux_sym_2758 z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (complex_analytic_of_matrix_lem_7 (fun k i => (M.aux_sym_5420 i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (aux_lt_lem_848 (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← norm_prod_eq_lem_3]
      rw [← norm_mul, prod_eq_lem_109, norm_one, one_mul]; exact aux_sym_9404 z c t k, fun j => by simp only [aux_eq_lem_11634, mp z c]⟩
  obtain ⟨B, hB, aux_sym_10112⟩ : ∃ B : V a → aux_sym_3528 q n, (∀ z t k, B z t k = MvPolynomial.eval (aux_sym_2758 z) (P t k) * ∏ j, (aux_sym_2758 z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (aux_sym_2758 z) (P t k) * ∏ j, (aux_sym_2758 z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [aux_eq_lem_11634]⟩
  have pB : ∀ t k, aux_sym_360 (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((aux_sym_360.aux_sym_1783 (aux_sym_2935 t k) fun j => (co j).2.1).mul ((aux_sym_360.aux_decl_100 univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.aux_sym_5420 i k).1
  have aux_sym_10007 : ∀ k, AuxStruct27 f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [aux_sym_10112, hp, ((M.aux_sym_5201 z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, AuxNs262 (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((aux_sym_10007 k).aux_sym_5420 ga aux_sym_4826 i z c).sub (h4 z i k), fun j _ z c ξ x => (aux_eq_lem_10965 (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.aux_sym_3790 j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := aux_mem_lem_193 c
    have y := aux_lt_lem_848 (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * aux_sym_9597 R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact norm_prod_le_of_complex_lem_4 (aux_sym_2418 t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.aux_sym_5201 z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right aux_sym_2140 (by positivity)).trans_eq ?_)
    rw [aux_eq_lem_16482]; ring
  choose v aux_sym_10943 aux_sym_1850 using fun k => aux_decl_21 ga aux_sym_4826 aux_sym_4960 (κ := aux_sym_8248 3 (3 + 2 * R + 9)) (fun g B aux_sym_2778 y2 h_step_28263 => aux_sym_2701 g B aux_sym_2778 y2 fun z x y => h_step_28263 z x (y.trans (by norm_num)))
    dp aux_sym_6979 (fun j => (co j).1) (aux_sym_10007 k) (aux_sym_9366 h1 h2 k) (i0 k) univ
  choose A aux_sym_2443 eA using aux_sym_10943
  rw [card_univ, Fintype.card_fin] at aux_sym_2443 aux_sym_1850
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (aux_sym_2443 k t).mono aux_sym_3929, fun z c i k => ?_⟩
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := ((aux_sym_1850 k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : aux_sym_9930 n) i k - (1 : aux_sym_9930 n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 aux_sym_647
  refine ⟨aux_sym_5336.trans w, fun j => le_trans (le_of_eq ?_) ((aux_sym_5555 j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [aux_sym_7535, fderiv_sub_const]

end aux_sym_4729.AuxNs475.aux_sym_8252
