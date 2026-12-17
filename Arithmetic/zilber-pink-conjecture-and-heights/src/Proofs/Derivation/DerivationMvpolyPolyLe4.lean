import Proofs.NumberField.NumberFieldDerivationMvpoly66
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.AuxNs2539
open MvPolynomial Finset AuxNs924
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 aux_sym_918 aux_sym_7320)
open aux_sym_6671.Z.aux_sym_3900 (aux_sym_899 aux_sym_2727)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem aux_sym_4604 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem aux_lem_7563 {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using aux_sym_4604 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem aux_sym_196 {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have aux_sym_3389 := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) aux_sym_3389)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left aux_sym_3389 (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using aux_sym_3389
  have p := pow_pos (one_pos.trans_le z) d
  have := aux_sym_4604 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg aux_sym_3389 p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) aux_sym_3389
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem aux_lem_90 : auxDef_1254 := fun k σ _ R Q v s y ω aux_sym_7269 n al aux_sym_1403 dq aux_sym_6886 s0 u hy eq => by
  have e := Real.one_le_exp s0
  have aux_sym_5336 : ∀ c : k, aux_sym_1701 R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := aux_sym_196 e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => aux_lem_7563 e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (aux_lem_7563 e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((aux_sym_6886 i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := aux_sym_196 e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ aux_sym_9569 R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (aux_sym_4604 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (card_le_of_mvpoly_lem_16 n (aux_sym_6886 i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (aux_sym_5336 _ ((aux_sym_6886 i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [aux_sym_1403.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (aux_le_lem_5047 (k := 2) aux_sym_7269)))
  have := aux_lem_14268 R
  have : 3 * R + 3 ≤ aux_sym_9569 R := by nlinarith [aux_le_lem_4 R]
  exact le_trans (by omega) (aux_sym_351 (a := 3) (x := aux_sym_9569 R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def aux_sym_1601 (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := aux_sym_4958 f N (2 ^ N)
theorem aux_sym_1601.up (h : aux_sym_4958 f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : aux_sym_1601 L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem aux_sym_1601.mul (h : aux_sym_1601 N f) (h' : aux_sym_1601 M g) : aux_sym_1601 (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem aux_sym_1601.add (h : aux_sym_1601 N f) (h' : aux_sym_1601 N g) : aux_sym_1601 (N + 1) (f + g) := aux_sym_1601.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem aux_sym_1601.aux_sym_191 (h : aux_sym_1601 N f) : aux_sym_1601 N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem aux_sym_1601.aux_sym_9758 (h : aux_sym_1601 N f) (r : σ → τ) : aux_sym_1601 N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem aux_sym_1601.aux_sym_1508 (aux_sym_838 : aux_sym_7320) (h : aux_sym_1601 N f) (i : σ) : aux_sym_1601 (N + N) (pderiv i f) :=
  aux_sym_1601.up (N := N) (M := N + N) (by rw [pow_add]; exact (aux_sym_838 σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem aux_lem_6211 : aux_sym_1601 N (1 : MvPolynomial σ ℤ) := aux_sym_1601.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem aux_lem_14135 : aux_sym_1601 N (0 : MvPolynomial σ ℤ) := aux_sym_1601.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def aux_sym_2504 (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, aux_sym_1601 N a ∧ aux_sym_1601 N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem aux_sym_1601.aux_sym_53 (h : aux_sym_1601 N f) : aux_sym_2504 e N (aeval e f) := ⟨f, 1, h, aux_lem_6211, by simp, by simp⟩
theorem aux_lem_11293 : aux_sym_2504 e N 0 := by simpa using (aux_lem_14135 (N := N)).aux_sym_53 (e := e)
theorem aux_sym_9669 : aux_sym_2504 e N 1 := by simpa using (aux_lem_6211 (N := N)).aux_sym_53 (e := e)
theorem aux_sym_2504.up (h : aux_sym_2504 e N q) (l : N ≤ M) : aux_sym_2504 e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, aux_sym_1601.up x l l, aux_sym_1601.up y l l, z⟩
theorem aux_sym_2504.mul (h : aux_sym_2504 e N p) (h' : aux_sym_2504 e M q) : aux_sym_2504 e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem aux_sym_2504.add (h : aux_sym_2504 e N p) (h' : aux_sym_2504 e M q) : aux_sym_2504 e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), aux_sym_1601.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem aux_sym_2504.aux_sym_191 (h : aux_sym_2504 e N q) : aux_sym_2504 e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.aux_sym_191, y, z, by rw [map_neg, neg_mul, w]⟩
theorem aux_sym_2504.aux_decl_130 (h : aux_sym_2504 e N q) : aux_sym_2504 e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem sum_lem_25 (t : Finset τ) {x : τ → K} (h : ∀ i, aux_sym_2504 e N (x i)) : aux_sym_2504 e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact aux_lem_11293
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem card_prod_mem_of_finset_lem_12 (t : Finset τ) {x : τ → K} (h : ∀ i, aux_sym_2504 e N (x i)) : aux_sym_2504 e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact aux_sym_9669
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem det_of_matrix_lem_14 {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, aux_sym_2504 e N (A i j)) : aux_sym_2504 e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (sum_lem_25 (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := card_prod_mem_of_finset_lem_12 univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.aux_sym_191
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem aux_decl_49 (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem aux_sym_2504.aux_sym_1508 (aux_sym_838 : aux_sym_7320) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, aux_sym_2504 e (N + N) (d (e j))) (h : aux_sym_2504 e N q) : aux_sym_2504 e (13 * N ^ 2) (d q) := by
  have k : ∀ a, aux_sym_1601 N a → aux_sym_2504 e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [aux_decl_49]
    exact (sum_lem_25 univ fun j => (x.aux_sym_1508 aux_sym_838 j).aux_sym_53.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).aux_sym_191).mul y.aux_sym_53.aux_decl_130).up (by nlinarith)
theorem aux_sym_6499 (p1 : aux_sym_918) (aux_sym_838 : aux_sym_7320) : derivationMvpolyCardDef := fun K κ _ _ _ s R δ e I aux_sym_7269 n st eq m l => by
  classical
  have aux_sym_8585 : 65536 ≤ R := aux_sym_7269
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have aux_sym_10836 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, aux_sym_2504 e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := aux_decl_49 (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [aux_sym_1492, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((aux_sym_1601.aux_sym_1508 aux_sym_838 aux_sym_1323 (some a)).aux_sym_9758 fun o => o.elim j I).aux_sym_191, (aux_sym_1601.aux_sym_1508 aux_sym_838 aux_sym_1323 none).aux_sym_9758 fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, aux_sym_899 δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ aux_sym_9569^[3 * m + 1] R ∧ ∀ q ∈ T, aux_sym_2504 e (aux_sym_9569^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, aux_sym_2504 e (aux_sym_9569 R) (e j) := fun j => by
        simpa using (aux_sym_1601.up (f := X j) (N := 1) (M := 0) (L := aux_sym_9569 R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (aux_le_lem_10351 R))
          (Nat.zero_le _)).aux_sym_53 (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [aux_sym_899, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ aux_sym_9569 R by nlinarith [aux_le_lem_4 R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).aux_decl_130]
    | succ m ih =>
      obtain ⟨T, t1, t2, aux_sym_9222⟩ := ih
      have l := aux_sym_2349 (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize aux_sym_9569^[3 * m + 1] R = N at t2 aux_sym_9222 l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ aux_sym_9569 N := (Fintype.card_piFinset_const T s).trans_le (aux_sym_32 (by omega) (by omega))
      have aux_sym_3501 : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, aux_sym_2504 e (N.factorial * (N * (13 * N ^ 2) + 1)) (aux_sym_2727 δ x) := fun x h =>
        (det_of_matrix_lem_14 fun a b => (aux_sym_9222 _ (Fintype.mem_piFinset.1 h b)).aux_sym_1508 (δ a) aux_sym_838 (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (aux_sym_10836.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (aux_sym_10836.trans l))))
      have two : ∀ a b, a ≤ aux_sym_9569 (aux_sym_9569 N) → b ≤ aux_sym_9569 (aux_sym_9569 N) → a + b ≤ aux_sym_9569^[3] N := fun a b x y =>
        show a + b ≤ aux_sym_9569 (aux_sym_9569 (aux_sym_9569 N)) by nlinarith [aux_le_lem_4 (aux_sym_9569 (aux_sym_9569 N))]
      have aux_sym_2926 : N.factorial * (N * (13 * N ^ 2) + 1) ≤ aux_sym_9569 (aux_sym_9569 N) := aux_sym_351 (aux_lem_14268 N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (aux_sym_32 (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => aux_sym_2727 δ x / aux_sym_2727 δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (aux_sym_2349 2 N)) ((card_image₂_le _ _ _).trans (aux_sym_351 c c))), fun q h => ?_⟩
      · rw [aux_sym_899, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (aux_sym_9222 q h).up (aux_sym_2349 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((aux_sym_3501 x a).mul (aux_sym_3501 x' b).aux_decl_130).up (two _ _ aux_sym_2926 aux_sym_2926)
  obtain ⟨T, t1, t2, aux_sym_9222⟩ := key m
  have top : aux_sym_9569 (aux_sym_9569^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' aux_sym_9569]
    refine (aux_le_lem_1168 _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((aux_lem_28344 (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (aux_le_lem_4 R)
  generalize aux_sym_9569^[3 * m + 1] R = N at t2 aux_sym_9222 top
  have aux_sym_6886 : ∀ a : MvPolynomial κ ℤ, aux_sym_1601 N a → AuxNs30 (A 1 R) a := fun a h =>
    aux_sym_2248 ⟨(p1 κ a N _ h).1.trans (aux_le_lem_10351 N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact aux_sym_8505 (aux_lem_17504 (K := ℤ) this Nat.one_le_two_pow) (aux_sym_32 (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((aux_le_lem_10351 N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := aux_sym_9222 q h; ⟨a, b, aux_sym_6886 a x, aux_sym_6886 b y, z⟩⟩
end aux_sym_4729.Z.AuxNs2539
