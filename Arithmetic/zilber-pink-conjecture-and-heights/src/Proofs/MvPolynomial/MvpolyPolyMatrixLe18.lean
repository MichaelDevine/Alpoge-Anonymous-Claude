import Proofs.Matrix.MatrixComplexEventually6
import Proofs.MvPolynomial.MvpolyPolyMatrixEq81
import Proofs.Convex.ConvexMvpolyMatrix10
import Proofs.Matrix.MatrixDetRingHom34

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.MvpolyPolyNs74
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K
open aux_sym_5162.Q (aux_sym_3679 aux_lem_9989 aux_ne_zero_lem_419 aux_eq_lem_16204 aux_eq_lem_13237 complex_finset_iff_lem_2)
open aux_sym_10665 (aux_decl_156)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_7836 (aux_sym_3395)
variable {D : AuxStruct54} {R d k a b e K W L : ℕ} {α : aux_sym_5046 D.n ℚ} {f : aux_sym_3583 D.n ℝ → ℂ} {x y : aux_sym_3583 D.n ℝ}

theorem aux_sym_357 {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, aux_sym_1323, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have aux_sym_8753 := g2 q (Finset.mem_range_succ_iff.1 aux_sym_1323)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem aux_sym_62 {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem aux_sym_8482 {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem aux_sym_5302 (B : aux_sym_6058 R) (n : D.n ≤ R) (h : aux_sym_7169 D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, aux_sym_10430 D D d α := by
  have l := fun i j => aux_sym_4729.K.AuxNs366.aux_sym_1298 R _ (aux_sym_4729.K.P.aux_sym_2284 (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (aux_sym_10118 (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := aux_sym_6671.Z.AuxNs34.det_lem_54 h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (aux_sym_3395 Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have aux_sym_10448 : ∀ (t : ℤ) (Y : aux_sym_5046 D.n ℤ), aux_sym_3395 (t • Y) = (t : ℚ) • aux_sym_3395 Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • aux_sym_3395 Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * aux_sym_3395 ·) Z.mul_adjugate
    simp only [aux_eq_lem_7136, aux_sym_10448, aux_sym_1308, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, aux_iff_lem_2089.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (aux_sym_6671.Z.AuxNs34.aux_lem_29732 h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := AuxNs4961.aux_sym_3081 B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact AuxNs4961.aux_sym_255 B (AuxNs4961.up f) (AuxNs4961.aux_sym_9569 B (le_trans (by exact_mod_cast t) (AuxNs4961.aux_sym_255 B (AuxNs4961.up (AuxNs4961.aux_sym_3081 B (j := 0) n))
      (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B f (AuxNs4961.ad B (j := 0) le_rfl (AuxNs4961.aux_sym_2745 B (by decide)))) (AuxNs4961.aux_sym_151 n)))) (AuxNs4961.aux_sym_2745 B (by decide)))
  · rw [aux_sym_10448, z, c, smul_smul, Int.cast_pow]
  · rw [aux_sym_10448, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem aux_sym_10218 (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖aux_sym_79 (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : aux_sym_10665.auxDef_10560)
include cn
theorem aux_sym_8744 (h : aux_sym_10430 D D d α) (m : x ∈ D.X) : aux_decl_156 D (aux_sym_79 α x) * ‖D.aux_sym_9256 (aux_decl_38 α) x‖ ^ 2 = aux_decl_156 D x := by
  have a : N.AuxNs120 D (aux_sym_4062 α) := ⟨isUnit_det_of_right_inverse (B := aux_sym_4062 α⁻¹) (by rw [← aux_sym_6671.L.aux_eq_lem_15563, aux_eq_lem_8832 h, aux_sym_6671.L.aux_eq_lem_4667]),
    aux_sym_6671.L.aux_eq_lem_6556 h.2.1⟩
  have u := (aux_sym_2902.Ab.aux_lem_19037 a).1
  have := ((cn D).1 _ (aux_sym_2902.Ab.aux_lem_19037 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (aux_sym_4062 α).map Complex.ofReal = aux_decl_38 α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (aux_decl_38 α).map star = aux_decl_38 α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : aux_sym_2902.SL)
include sl
theorem aux_lem_29490 (h : aux_sym_10430 D D d α) (w : D.AuxStruct153 3 k f) : D.AuxStruct153 (3 * d ^ 2) k (aux_sym_5162.Q.aux_sym_273 k α f) := by
  refine ⟨(((sl D _ (aux_lem_9989 h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := aux_sym_3679 (M := 3) ((mul_one d).subst (motive := fun d => aux_sym_10430 D D d _) (aux_lem_5129 h (aux_lem_11085 g))) h (A := Z * γ.1)
    (by rw [aux_eq_lem_7136, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((aux_iff_lem_611.1 g).2 l j).mul_left _
  rw [← aux_eq_lem_2869, aux_eq_lem_16204 cn (aux_lem_11085 g) m, v, aux_eq_lem_13237 cn w u h m, complex_eq_lem_569]

theorem aux_sym_216 (aux_sym_4960 : aux_sym_7103.auxDef_3028) {C : D.AuxNs171} (h : aux_sym_10430 D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : aux_sym_2962.AuxStruct50 3 k (C.θ 3))
    (aux_sym_10007 : subgroupDef_26 D (3 * d ^ 2) b) (aux_sym_10449 : normDef_14 D b) (co : normDef_15 D b) (cm : mvpolyComplexNormDef_14 a e C) (l1 : b ≤ a) (aux_sym_1247 : a ≤ e)
    (aux_sym_2187 : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (aux_sym_3490 : (b * (1 + e ^ 5)) ^ b ≤ K) (aux_sym_10256 : K ^ (k + 1) ≤ W) (aux_sym_6523 : 2 * a ≤ W)
    (aux_sym_2344 : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖aux_sym_5162.Q.aux_sym_273 k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, aux_sym_5270, aux_sym_4243, -, aux_sym_4002⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, aux_sym_4537⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 aux_sym_4537).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_8482 (s := aux_sym_9652 D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (aux_sym_4243 i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (aux_sym_10449 k _ 0 (aux_sym_4243 o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have aux_sym_3296 : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) aux_sym_2187
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := aux_sym_357 T fun Z => aux_sym_5162.Q.aux_sym_273 k (α * aux_sym_3395 Z) (C.θ 3 · i) y / C.θ 3 y o
  have aux_sym_10146 : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have aux_sym_10569 := aux_lem_29490 cn sl h (aux_sym_4243 i)
  have fg : D.AuxStruct153 (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - aux_sym_5162.Q.aux_sym_273 k α (C.θ 3 · i) p :=
    have u := aux_sym_7188.K.of_complex_lem_757 (2 * c) (aux_sym_7188.K.aux_lem_14267 (aux_sym_4243 o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(aux_sym_10665.P.aux_sym_10006 D).sub_mem u.1 aux_sym_10569.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (aux_sym_10569.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := complex_finset_iff_lem_2 cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, aux_sym_838⟩ := aux_sym_4960 D 3 k 1 _ _ S ⟨aux_sym_5270, fun j f => ⟨aux_sym_4002 j f, fun ⟨P, u, v⟩ => aux_sym_7188.K.aux_lem_7548
    (aux_sym_7188.K.eval_of_mvpoly_complex_lem (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.AuxStruct153 3 k _) (aux_sym_4243 o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have aux_sym_9551 : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, aux_sym_838, norm_prod]
    simp only [zero_sub, norm_neg]
  have aux_sym_10871 : ∀ G ∈ S, ∃ Z ∈ T, aux_sym_10430 D D 1 (aux_sym_3395 Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - aux_sym_5162.Q.aux_sym_273 k (α * aux_sym_3395 Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, aux_sym_8753⟩ := aux_sym_10007.2 γ⁻¹ (inv_mem (aux_sym_10111 (one_dvd 3) g))
    have aux_sym_10939 : τ⁻¹ ∈ D.aux_sym_5807 3 := by simpa using mul_mem (aux_sym_10111 (dvd_mul_right 3 _) aux_sym_8753) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      aux_lem_11085 aux_sym_10939, funext fun p => ?_⟩
    have u4 := aux_eq_lem_13237 cn fg (inv_mem aux_sym_8753) (aux_lem_11085 aux_sym_10939) p.2
    rw [← aux_lem_23664, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (aux_ne_zero_lem_419 cn (aux_lem_11085 aux_sym_10939) p.2).1)).2 ?_)
    have h_step_45198 : C.θ 3 (aux_sym_47 τ⁻¹ p) o = _ * C.θ 3 p o := (aux_sym_4243 o).2 _ aux_sym_10939 p p.2
    beta_reduce
    rw [aux_eq_lem_16204 cn (aux_lem_11085 aux_sym_10939) p.2, aux_eq_lem_2869, h_step_45198, complex_eq_lem_569]
    change _ = (2 * c * C.θ 3 p o - aux_sym_5162.Q.aux_sym_273 k (α * aux_sym_5088 τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := aux_sym_10871 G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans aux_sym_3296)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans aux_sym_2187).trans aux_sym_1247
  have aux_sym_2926 : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → aux_sym_68 b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨aux_lem_31275 w aux_sym_3490, fun j => (aux_sym_10449 k _ _ (aux_sym_4243 j) (fun q u => (norm_le_pi_norm _ j).trans (aux_sym_9616 q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ aux_lt_lem_489.le (aux_lem_31275 w aux_sym_3490) _).trans (by exact_mod_cast aux_sym_10256)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (aux_sym_9551 ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, aux_sym_8753, rfl⟩ := aux_sym_10871 G u
    have q := aux_lem_5129 h aux_sym_8753
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_2926 p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have aux_sym_5404 := (aux_sym_2926 (aux_sym_79 (α * aux_sym_3395 Z) p) (q.2.1.2 p v.1) (by
      rw [aux_lem_12298]
      refine (aux_sym_10218 s n).trans ((mul_le_mul_of_nonneg_left ((aux_sym_10218 (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans aux_sym_1247))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, aux_sym_3044, -⟩ := (cn D).2.2.2.2
    have g1 := aux_sym_8744 cn q v.1
    have g2 := (aux_sym_3044 _ (q.2.1.2 p v.1)).2.1
    have aux_sym_8244 := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right aux_sym_8407 (aux_sym_3044 p v.1).1.le)
    have aux_sym_3336 := norm_pos_iff.2 (aux_ne_zero_lem_419 cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := aux_le_lem_1824.trans aux_sym_8407
    have aux_sym_10718 : 1 ≤ W * ‖D.aux_sym_9256 (aux_decl_38 (α * aux_sym_3395 Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast aux_sym_10256)) (by positivity))
      replace aux_sym_8244 := aux_sym_8244.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul aux_sym_10146 (aux_sym_6691 o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [aux_sym_5162.Q.aux_sym_273, norm_div, norm_pow, div_le_iff₀ (pow_pos aux_sym_3336 k), mul_assoc]
    exact aux_sym_5404.trans (le_mul_of_one_le_right (by positivity) aux_sym_10718)) x (aux_lem_19794 l1 x1) y m
  rw [aux_sym_9551 ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := aux_sym_62 t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := aux_sym_10871 G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos aux_sym_9368 _))
  have aux_sym_4170 : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans aux_sym_2187; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) aux_sym_2344
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (aux_sym_5162.Q.aux_sym_273 ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right aux_sym_10146 t0.le)) r)

theorem aux_decl_212 (aux_sym_4960 : aux_sym_7103.auxDef_3028) {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F) (red : auxDef_12687 F) (co : auxDef_10560 F) (aux_sym_10449 : auxDef_2474 F) (cm : auxDef_10406 F S) : aux_sym_7685 (aux_sym_8270 F) S := by
  intro D R b s l α q k h_step_2713 bs y m
  obtain ⟨a1, d, d1, h⟩ := aux_sym_5302 s.1 s.2.1.1 q
  have B := (aux_lem_3922 g s 4).1
  have aux_sym_7296 := (aux_lem_3922 g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.aux_lem_28344 g j.zero_le R
  have aux_sym_6544 : ∀ j, D.n ≤ A j (F^[2] R) := fun j => AuxNs4961.aux_sym_151 (s.2.1.1.trans (r 2))
  have aux_sym_9087 : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => AuxNs4961.aux_sym_151 (J.aux_lem_28344 g (by decide) R)
  have aux_sym_6438 : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => AuxNs4961.aux_sym_151 (J.aux_lem_28344 g (by decide) R)
  have c := aux_sym_216 cn sl aux_sym_4960 (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (AuxNs4961.ad s.1 (j := 0) le_rfl (AuxNs4961.aux_sym_2745 s.1 (by decide))).trans (aux_le_lem_3118 g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (aux_lem_3922 g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((AuxNs4961.aux_sym_255 s.1 (AuxNs4961.aux_sym_2745 s.1 (by decide)) (AuxNs4961.aux_sym_9569 s.1 d1 (AuxNs4961.aux_sym_2745 s.1 (by decide)))).trans (aux_le_lem_3118 g (i := 0) (k := 1) R)))
    (AuxNs1431.at aux_sym_10449 g s 0 2) (AuxNs1431.at co g s 0 2) (AuxNs1431.at cm g s 3 4) (J.aux_lem_28344 g (a := 2) (by decide) R) (aux_sym_6438 0)
    ((AuxNs4961.aux_sym_9569 aux_sym_7296 (AuxNs4961.aux_sym_9569 aux_sym_7296 (AuxNs4961.ad aux_sym_7296 (AuxNs4961.aux_sym_255 aux_sym_7296 (j := 0) (AuxNs4961.aux_sym_2745 aux_sym_7296 (by decide)) le_rfl) (AuxNs4961.aux_sym_2745 aux_sym_7296 (by decide))) (aux_sym_6544 _)) (aux_sym_6544 _)).trans
      (aux_le_lem_3118 g (i := 2) (k := 3) R))
    (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (aux_sym_9087 _) (AuxNs4961.ad B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_9569 B (j := 0) le_rfl (AuxNs4961.aux_sym_2745 B (by decide))))) (aux_sym_9087 _))
    (AuxNs4961.aux_sym_9569 B le_rfl (AuxNs4961.ad B (AuxNs4961.aux_sym_151 (h_step_2713.trans (r 4))) (AuxNs4961.aux_sym_2745 B (by decide)))) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (aux_sym_6438 _))
    (AuxNs4961.ad B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_9569 B le_rfl (AuxNs4961.aux_sym_2745 B (by decide)))) (aux_sym_6438 _)))
      (AuxNs4961.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((AuxNs4961.aux_sym_9569 B le_rfl (AuxNs4961.aux_sym_2745 B (by decide : 2 ≤ _))).trans (aux_le_lem_3118 g (i := 4) (k := 6) R)).trans (aux_le_lem_3286 g l)
  obtain ⟨_, _, aux_sym_3044, -⟩ := (cn D).2.2.2.2
  have aux_sym_6713 := (aux_sym_3044 y m).1
  have g1 := (aux_sym_3044 _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (aux_sym_79 α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.aux_sym_9256 (aux_decl_38 α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [aux_sym_5162.Q.aux_sym_273, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (aux_ne_zero_lem_419 cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← aux_sym_8744 cn h m]
  change _ * aux_decl_156 D (aux_sym_79 α y) ^ k = _
  ring

end aux_sym_4729.aux_sym_3388.MvpolyPolyNs74
