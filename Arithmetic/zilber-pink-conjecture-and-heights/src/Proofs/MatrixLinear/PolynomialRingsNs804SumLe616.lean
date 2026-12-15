import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs804
open MvPolynomial Finset PolynomialRingsNs274
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 PolynomialRingsNs244 MatrixLinearNs1854)
open PureShimura.Z.PolynomialRingsNs856 (CoreArithmeticNs428 derivCoeffNatDegDef)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem sum_le_lem_616 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem poly_eq_zero_lem_8 {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using sum_le_lem_616 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem matrix_linear_exists_of_poly_lem {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have matrix_linear_eq_lem_4104 := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) matrix_linear_eq_lem_4104)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left matrix_linear_eq_lem_4104 (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using matrix_linear_eq_lem_4104
  have p := pow_pos (one_pos.trans_le z) d
  have := sum_le_lem_616 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg matrix_linear_eq_lem_4104 p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) matrix_linear_eq_lem_4104
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem exp_abs_eq_lem : IsPolynomialRingsEqPred76 := fun k σ _ R Q v s y ω matrix_linear_mem_of_mvpoly_poly_lem_134 n al mvpolyPolyDef_182 dq mvpolyPolyIdealDef_138 s0 u hy eq => by
  have e := Real.one_le_exp s0
  have linear_recurrence_eq_lem_486 : ∀ c : k, PolynomialRingsNs410 R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := matrix_linear_exists_of_poly_lem e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => poly_eq_zero_lem_8 e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (poly_eq_zero_lem_8 e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((mvpolyPolyIdealDef_138 i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := matrix_linear_exists_of_poly_lem e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ tensorPower R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (sum_le_lem_616 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (card_supp_le_of_tot_deg_lem_6 n (mvpolyPolyIdealDef_138 i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (linear_recurrence_eq_lem_486 _ ((mvpolyPolyIdealDef_138 i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [mvpolyPolyDef_182.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (mvpoly_poly_le_lem_174 (k := 2) matrix_linear_mem_of_mvpoly_poly_lem_134)))
  have := polynomial_rings_le_lem_838 R
  have : 3 * R + 3 ≤ tensorPower R := by nlinarith [sqrt_norm_sum_le_lem R]
  exact le_trans (by omega) (tensor_liouville_le_lem_8 (a := 3) (x := tensorPower R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def MatrixLinearNs466 (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := MatrixLinearNs1270 f N (2 ^ N)
theorem MatrixLinearNs466.up (h : MatrixLinearNs1270 f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : MatrixLinearNs466 L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem MatrixLinearNs466.mul (h : MatrixLinearNs466 N f) (h' : MatrixLinearNs466 M g) : MatrixLinearNs466 (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem MatrixLinearNs466.add (h : MatrixLinearNs466 N f) (h' : MatrixLinearNs466 N g) : MatrixLinearNs466 (N + 1) (f + g) := MatrixLinearNs466.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem MatrixLinearNs466.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs466 N f) : MatrixLinearNs466 N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem MatrixLinearNs466.core_arithmetic_eq_lem_22754 (h : MatrixLinearNs466 N f) (r : σ → τ) : MatrixLinearNs466 N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem MatrixLinearNs466.deriv_sum_eq_of_coeff_lem (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (h : MatrixLinearNs466 N f) (i : σ) : MatrixLinearNs466 (N + N) (pderiv i f) :=
  MatrixLinearNs466.up (N := N) (M := N + N) (by rw [pow_add]; exact (core_arithmetic_ne_zero_lem_70 σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem mvpoly_poly_eq_zero_lem_76 : MatrixLinearNs466 N (1 : MvPolynomial σ ℤ) := MatrixLinearNs466.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem finrank_val_exists_of_mvpoly_poly_lem : MatrixLinearNs466 N (0 : MvPolynomial σ ℤ) := MatrixLinearNs466.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def MatrixLinearNs718 (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, MatrixLinearNs466 N a ∧ MatrixLinearNs466 N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem MatrixLinearNs466.matrix_linear_exists_lem (h : MatrixLinearNs466 N f) : MatrixLinearNs718 e N (aeval e f) := ⟨f, 1, h, mvpoly_poly_eq_zero_lem_76, by simp, by simp⟩
theorem matrix_linear_eq_lem_4728 : MatrixLinearNs718 e N 0 := by simpa using (finrank_val_exists_of_mvpoly_poly_lem (N := N)).matrix_linear_exists_lem (e := e)
theorem matrix_linear_le_lem_2192 : MatrixLinearNs718 e N 1 := by simpa using (mvpoly_poly_eq_zero_lem_76 (N := N)).matrix_linear_exists_lem (e := e)
theorem MatrixLinearNs718.up (h : MatrixLinearNs718 e N q) (l : N ≤ M) : MatrixLinearNs718 e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, MatrixLinearNs466.up x l l, MatrixLinearNs466.up y l l, z⟩
theorem MatrixLinearNs718.mul (h : MatrixLinearNs718 e N p) (h' : MatrixLinearNs718 e M q) : MatrixLinearNs718 e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem MatrixLinearNs718.add (h : MatrixLinearNs718 e N p) (h' : MatrixLinearNs718 e M q) : MatrixLinearNs718 e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), MatrixLinearNs466.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem MatrixLinearNs718.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs718 e N q) : MatrixLinearNs718 e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.mvpoly_poly_eq_lem_14, y, z, by rw [map_neg, neg_mul, w]⟩
theorem MatrixLinearNs718.core_arithmetic_eq_lem_90 (h : MatrixLinearNs718 e N q) : MatrixLinearNs718 e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem card_abs_sum_mem_lem (t : Finset τ) {x : τ → K} (h : ∀ i, MatrixLinearNs718 e N (x i)) : MatrixLinearNs718 e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact matrix_linear_eq_lem_4728
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem matrix_det_card_mem_lem_6 (t : Finset τ) {x : τ → K} (h : ∀ i, MatrixLinearNs718 e N (x i)) : MatrixLinearNs718 e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact matrix_linear_le_lem_2192
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem matrix_det_eq_lem_240 {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, MatrixLinearNs718 e N (A i j)) : MatrixLinearNs718 e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (card_abs_sum_mem_lem (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := matrix_det_card_mem_lem_6 univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.mvpoly_poly_eq_lem_14
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem log_card_sum_le_lem (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem MatrixLinearNs718.deriv_sum_eq_of_coeff_lem (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, MatrixLinearNs718 e (N + N) (d (e j))) (h : MatrixLinearNs718 e N q) : MatrixLinearNs718 e (13 * N ^ 2) (d q) := by
  have k : ∀ a, MatrixLinearNs466 N a → MatrixLinearNs718 e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [log_card_sum_le_lem]
    exact (card_abs_sum_mem_lem univ fun j => (x.deriv_sum_eq_of_coeff_lem core_arithmetic_ne_zero_lem_70 j).matrix_linear_exists_lem.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).mvpoly_poly_eq_lem_14).mul y.matrix_linear_exists_lem.core_arithmetic_eq_lem_90).up (by nlinarith)
theorem matrix_linear_eq_zero_lem_982 (p1 : PolynomialRingsNs244) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) : CardStruct134 := fun K κ _ _ _ s R δ e I matrix_linear_mem_of_mvpoly_poly_lem_134 n st eq m l => by
  classical
  have matrix_linear_prop_lem_1956 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have zmodDef_400 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, MatrixLinearNs718 e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := log_card_sum_le_lem (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [core_arithmetic_exists_lem_182, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((MatrixLinearNs466.deriv_sum_eq_of_coeff_lem core_arithmetic_ne_zero_lem_70 witt_subspace_eq_lem_336 (some a)).core_arithmetic_eq_lem_22754 fun o => o.elim j I).mvpoly_poly_eq_lem_14, (MatrixLinearNs466.deriv_sum_eq_of_coeff_lem core_arithmetic_ne_zero_lem_70 witt_subspace_eq_lem_336 none).core_arithmetic_eq_lem_22754 fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, CoreArithmeticNs428 δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ tensorPower^[3 * m + 1] R ∧ ∀ q ∈ T, MatrixLinearNs718 e (tensorPower^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, MatrixLinearNs718 e (tensorPower R) (e j) := fun j => by
        simpa using (MatrixLinearNs466.up (f := X j) (N := 1) (M := 0) (L := tensorPower R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (matrix_linear_exists_lem_1464 R))
          (Nat.zero_le _)).matrix_linear_exists_lem (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [CoreArithmeticNs428, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ tensorPower R by nlinarith [sqrt_norm_sum_le_lem R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).core_arithmetic_eq_lem_90]
    | succ m ih =>
      obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := ih
      have l := polynomial_rings_le_lem_384 (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize tensorPower^[3 * m + 1] R = N at t2 matrix_linear_le_lem_2088 l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ tensorPower N := (Fintype.card_piFinset_const T s).trans_le (artin_galois_le_of_nat_deg_lem (by omega) (by omega))
      have derivDef_58 : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, MatrixLinearNs718 e (N.factorial * (N * (13 * N ^ 2) + 1)) (derivCoeffNatDegDef δ x) := fun x h =>
        (matrix_det_eq_lem_240 fun a b => (matrix_linear_le_lem_2088 _ (Fintype.mem_piFinset.1 h b)).deriv_sum_eq_of_coeff_lem (δ a) core_arithmetic_ne_zero_lem_70 (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (zmodDef_400.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (zmodDef_400.trans l))))
      have two : ∀ a b, a ≤ tensorPower (tensorPower N) → b ≤ tensorPower (tensorPower N) → a + b ≤ tensorPower^[3] N := fun a b x y =>
        show a + b ≤ tensorPower (tensorPower (tensorPower N)) by nlinarith [sqrt_norm_sum_le_lem (tensorPower (tensorPower N))]
      have IsMvpolyPolyCardExistsPred10 : N.factorial * (N * (13 * N ^ 2) + 1) ≤ tensorPower (tensorPower N) := tensor_liouville_le_lem_8 (polynomial_rings_le_lem_838 N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (artin_galois_le_of_nat_deg_lem (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => derivCoeffNatDegDef δ x / derivCoeffNatDegDef δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (polynomial_rings_le_lem_384 2 N)) ((card_image₂_le _ _ _).trans (tensor_liouville_le_lem_8 c c))), fun q h => ?_⟩
      · rw [CoreArithmeticNs428, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (matrix_linear_le_lem_2088 q h).up (polynomial_rings_le_lem_384 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((derivDef_58 x a).mul (derivDef_58 x' b).core_arithmetic_eq_lem_90).up (two _ _ IsMvpolyPolyCardExistsPred10 IsMvpolyPolyCardExistsPred10)
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := key m
  have top : tensorPower (tensorPower^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' tensorPower]
    refine (polynomial_rings_le_lem_240 _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((abs_le_of_mono_lem_12 (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (sqrt_norm_sum_le_lem R)
  generalize tensorPower^[3 * m + 1] R = N at t2 matrix_linear_le_lem_2088 top
  have mvpolyPolyIdealDef_138 : ∀ a : MvPolynomial κ ℤ, MatrixLinearNs466 N a → PolynomialRingsNs8 (A 1 R) a := fun a h =>
    polynomial_rings_eq_lem_1320 ⟨(p1 κ a N _ h).1.trans (matrix_linear_exists_lem_1464 N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact polynomial_rings_le_lem_1476 (polynomial_rings_le_of_abs_lem_8 (K := ℤ) this Nat.one_le_two_pow) (artin_galois_le_of_nat_deg_lem (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((matrix_linear_exists_lem_1464 N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := matrix_linear_le_lem_2088 q h; ⟨a, b, mvpolyPolyIdealDef_138 a x, mvpolyPolyIdealDef_138 b y, z⟩⟩
end PureShimuraBounds.Z.PolynomialRingsNs804
