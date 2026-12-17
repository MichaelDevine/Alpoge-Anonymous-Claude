import Proofs.Measure.MeasureIntegrableIntegral114
import Proofs.Matrix.MatrixDetSubmoduleEq35
import Proofs.Matrix.MatrixFinrankSubmoduleLe5
import Proofs.Matrix.MatrixDetFinrankEq27

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs915.MatrixLinearMapNs4
open Matrix Complex Metric aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_9159
variable {n j : ℕ} {L : MatrixSumStruct n} {x y b : aux_sym_3583 n ℝ} {N : Seminorm ℝ (aux_sym_3583 n ℝ)} (m : AuxStruct196 L y N) (h : y ∈ aux_sym_8060 L)
include m h
theorem aux_sym_4639 (k : b ∈ aux_sym_3452 L y) {r : ℝ} (l : N (aux_sym_4184 L y b - y) ≤ r) (l' : N b ≤ r) {u : aux_sym_3583 n ℝ} (o : N u ≤ 1) :
    N ((aux_sym_2332 L y * aux_sym_2332 L (aux_sym_4184 L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have aux_sym_4826 : ∀ w, N (aux_sym_2332 L y *ᵥ w) ≤ N w := fun w => aux_le_lem_7644 (by rw [m.sq, m.sq, aux_sym_1750, aux_sym_1750, aux_decl_268 h, aux_eq_lem_3627])
  have e := eq_add_of_sub_eq (aux_eq_lem_13299 k)
  obtain ⟨d, hd⟩ : ∃ d, aux_sym_4184 L y b = y + d := ⟨aux_sym_4184 L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have aux_sym_6612 := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.aux_sym_1028 b d).trans ((mul_le_mul l' l (apply_nonneg N d) aux_sym_6612).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, aux_sym_5935, aux_sym_8511, aux_eq_lem_5927, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have aux_sym_5420 := congrArg (· *ᵥ u) (k.1.aux_sym_19 h)
  have e1 : aux_sym_2332 L (y + d) *ᵥ u = aux_sym_2332 L y *ᵥ u - (4 : ℝ) • aux_sym_2332 L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [aux_sym_2332, aux_sym_5935, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at aux_sym_5420 h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • aux_sym_5420
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, aux_decl_268 h, aux_decl_268 h, show ∀ a b c : aux_sym_3583 n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (aux_sym_4826 _).trans ?_
  have p : ∀ {v w : aux_sym_3583 n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.aux_sym_1028 _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem aux_sym_1035 (hx : x ∈ aux_sym_8060 L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • aux_sym_9137 L y - aux_sym_9137 L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((aux_lem_13689 h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (aux_lem_13689 hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.aux_sym_158 x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem le_of_matrix_lem_17 (aux_sym_5088 : matrixDef_258) (hx : x ∈ aux_sym_8060 L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : aux_sym_3583 j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((aux_sym_2332 L y * aux_sym_2332 L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * aux_sym_1573 (aux_sym_9137 L y) B ^ 2 ≤ aux_sym_1573 (aux_sym_9137 L x) B * aux_sym_1573 (aux_sym_9137 L (aux_sym_2332 L y *ᵥ x)) B := by
  have i : (aux_sym_2332 L y * aux_sym_2332 L x)⁻¹ = aux_sym_2332 L x * aux_sym_2332 L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (aux_sym_2332 L x), aux_eq_lem_5418 hx.1, one_mul, aux_eq_lem_5418 h.1])
  have a : aux_sym_9137 L y * (aux_sym_2332 L y * aux_sym_2332 L x) = aux_sym_9137 L x := by rw [aux_sym_9137, aux_sym_9137, neg_mul, mul_assoc, ← mul_assoc (aux_sym_2332 L y), aux_eq_lem_5418 h.1, one_mul]
  have a' : aux_sym_9137 L y * (aux_sym_2332 L x * aux_sym_2332 L y) = aux_sym_9137 L (aux_sym_2332 L y *ᵥ x) := by
    rw [aux_sym_9137, aux_sym_9137, (aux_lem_19859 h.1).aux_sym_2332 (aux_eq_lem_5418 h.1), neg_mul, mul_assoc, mul_assoc]
  have := aux_sym_5088 n j (aux_sym_9137 L y) (aux_sym_2332 L y * aux_sym_2332 L x) B 16 δ u (aux_lem_13689 h) (a ▸ aux_lem_13689 hx) r (by norm_num) (a ▸ aux_sym_1035 m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem aux_sym_7269 {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem aux_sym_2728 : auxDef_11097 := fun _ aux_sym_5088 D t P R c d β χ aux_sym_6833 hI id ir aux_sym_2847 aux_sym_2682 ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := aux_exists_lem_70 h
  have e : ∀ v, aux_sym_8639 D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have aux_sym_4799 : (8192 : ℝ) ≤ R := by exact_mod_cast aux_sym_6833.1
  replace aux_sym_2847 : (c : ℝ) ≤ R := Nat.cast_le.2 aux_sym_2847
  replace aux_sym_2682 : (d : ℝ) ≤ R := Nat.cast_le.2 aux_sym_2682
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 aux_sym_6833.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir aux_sym_4799 aux_sym_2847 aux_sym_2682 nR
  have aux_sym_8675 := aux_sym_7269 aux_sym_4799
  obtain ⟨r, aux_sym_6612, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) aux_sym_6612]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right aux_sym_4799 (by positivity)
  have aux_sym_1252 : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right aux_sym_4799 aux_sym_6612.le
  have aux_sym_5381 : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ aux_sym_6612.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] aux_sym_3583 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ aux_sym_3452 D.L D.y₀ ∧ χ a = aux_sym_4184 D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (aux_lem_2630 h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, aux_eq_lem_4620 h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (aux_eq_lem_8471 _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.aux_sym_1139.1, aux_decl_452, e, zero_sub, norm_neg] at u w
    have w' := aux_le_lem_7644 w
    refine ⟨k, f.symm, w', aux_le_lem_7644 (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (aux_sym_4184 D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (aux_eq_lem_13299 k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.aux_sym_1028 (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul aux_sym_2847 (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have aux_sym_1323 : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have aux_sym_1492 : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (aux_sym_5381 6) (by norm_num)) q0 (by nlinarith)
  have aux_sym_4257 : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (aux_sym_5381 6)).trans aux_sym_1323)
  have aux_sym_9620 : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_8675 (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, aux_sym_6612, by linarith, aux_sym_9620.trans (mul_le_mul_of_nonneg_left aux_sym_1492 (le_trans (by positivity) aux_sym_8675)), aux_sym_4257, aux_sym_9620, aux_sym_1492.trans aux_sym_4257,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have aux_sym_3843 := fun a o => aux_sym_10142 (ch.pt a o).1.1
  have aux_sym_6713 : 0 < aux_sym_1573 (aux_sym_9137 D.L D.y₀) B := (E.of_matrix_lem_72 (aux_lem_13689 h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < aux_sym_1573 (aux_sym_9137 D.L (χ a)) B / aux_sym_1573 (aux_sym_9137 D.L D.y₀) B := fun a o =>
    div_pos (E.of_matrix_lem_72 (aux_lem_13689 (aux_sym_3843 a o)) rk).det_pos aux_sym_6713
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have aux_sym_6568 : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (aux_sym_1573 (aux_sym_9137 D.L (χ a)) B / aux_sym_1573 (aux_sym_9137 D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((aux_sym_2332 D.L D.y₀ * aux_sym_2332 D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (aux_sym_6568 a o)).ne').symm, div_mul_div_comm, ← sq, ch.aux_sym_2786 a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (le_of_matrix_lem_17 m h aux_sym_5088 (aux_sym_3843 a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ aux_sym_6713).2 (le_of_matrix_lem_130 (aux_lem_13689 (aux_sym_3843 a o)) (aux_sym_1035 m h (aux_sym_3843 a o) (l1 a o)) B (matrix_injective_lem_19 B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left aux_sym_6612.le (aux_sym_5381 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (aux_sym_6568 _ a)], up _ a⟩) (abs_nonneg _) aux_sym_6612.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have aux_sym_10448 : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, aux_sym_3399⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, eq_of_matrix_lem_502, iso, zero_mulVec, dotProduct_zero]⟩)
    have aux_sym_9569 : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace aux_sym_3399 := fun z => aux_sym_3399 _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 aux_sym_3399
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 aux_sym_3399 aux_sym_9569
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := aux_le_lem_7644 (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := aux_le_lem_7644 (v1.trans_eq (one_pow 2).symm)
    let aux_sym_7106 := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have aux_sym_4811 : ∀ a a' ε ε', aux_sym_7106 a ε → aux_sym_7106 a' ε' → aux_sym_7106 (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, aux_sym_5935, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        aux_sym_7106 (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := hb _ (ms i k)
      have aux_sym_6360 : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [aux_sym_5381 5]) (pow_pos aux_sym_6612 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos aux_sym_6612 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos aux_sym_6612 5).le) (lo.trans_le aux_sym_6360).not_ge)
      replace hz := aux_le_lem_7644 (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos aux_sym_6612 4]))
      rw [nm, aux_sym_5555] at aux_sym_3657
      have a := aux_sym_4639 m h aux_sym_5336 aux_sym_3657 ((m.aux_sym_2926 h aux_sym_5336).2.trans aux_sym_3657) x1
      rw [aux_sym_5555] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs aux_sym_6612.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, aux_sym_8511, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, aux_sym_10896⟩ := (ch.aux_sym_4391 (Lie.aux_sym_6817 D.L D.y₀ v)).2 ⟨aux_eq_lem_6000 (aux_eq_lem_15311 ((aux_iff_lem_1958 h).1 mv)), by
      rw [Lie.aux_sym_6817, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, f, Lie.aux_sym_1028, aux_sym_10576.aux_sym_1028 hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) aux_sym_10896).trans (aux_eq_lem_8471 _ v)
    have al : ∀ s : Finset (Fin d), aux_sym_7106 (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [aux_eq_zero_lem_1359]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine aux_sym_4811 _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt aux_sym_10448
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne aux_sym_6612.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ aux_sym_6612.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact aux_sym_4811 _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) aux_sym_6612.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) aux_sym_6612.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := aux_sym_6529.AuxNs3411.aux_le_lem_6868 hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, aux_sym_9569, mulVec_mulVec z] at k
    have k' := (aux_sym_3399 z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right aux_sym_2682 (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos aux_sym_6612 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.aux_sym_373 (pow_pos aux_sym_6612 6) (aux_sym_5381 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg aux_sym_6713.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ aux_sym_6713.ne').symm).trans ((Real.mul_rpow u.le aux_sym_6713.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end aux_sym_4729.AuxNs915.MatrixLinearMapNs4
