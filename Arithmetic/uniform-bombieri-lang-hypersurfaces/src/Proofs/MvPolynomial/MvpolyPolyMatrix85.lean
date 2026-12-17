import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs924
open Finset
open scoped Nat

def aux_sym_9569 (x : ℕ) : ℕ := (x + 2) ^ (x + 2)
theorem aux_sym_32 {a b x : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) : a ^ b ≤ aux_sym_9569 x :=
  (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)
theorem aux_sym_4375 : Monotone aux_sym_9569 := fun _ _ h => aux_sym_32 (by omega) (by omega)
theorem aux_le_lem_4 (x : ℕ) : (x + 2) * (x + 2) ≤ aux_sym_9569 x := (sq _).symm.trans_le (aux_sym_32 le_rfl (by omega))
theorem aux_sym_351 {a b x : ℕ} (ha : a ≤ x) (hb : b ≤ x) : a * b ≤ aux_sym_9569 x := (Nat.mul_le_mul (by omega) (by omega)).trans (aux_le_lem_4 x)
theorem aux_le_lem_10351 (x : ℕ) : x ≤ aux_sym_9569 x := by nlinarith [aux_le_lem_4 x]
theorem aux_lem_14268 (x : ℕ) : x ! ≤ aux_sym_9569 x := (Nat.factorial_le_pow x).trans (aux_sym_32 (by omega) (by omega))
theorem aux_sym_2349 (k x : ℕ) : x ≤ aux_sym_9569^[k] x := Function.id_le_iterate_of_id_le aux_le_lem_10351 k x
theorem aux_lem_25700 {k l : ℕ} (h : k ≤ l) (x : ℕ) : aux_sym_9569^[k] x ≤ aux_sym_9569^[l] x := Function.monotone_iterate_of_id_le aux_le_lem_10351 h x
theorem aux_le_lem_7066 (x : ℕ) : aux_sym_9569 x ≤ ack 3 (ack 3 x) := by
  have a : (x + 2) * (x + 2) + 2 ≤ 2 ^ (x + 3) := by
    induction x with
    | zero => norm_num
    | succ n h => rw [show n + 1 + 3 = n + 3 + 1 from rfl, pow_succ]; nlinarith
  have b : aux_sym_9569 x ≤ 2 ^ ((x + 2) * (x + 2)) := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans (pow_mul _ _ _).ge
  have c := Nat.pow_le_pow_right two_pos a
  have d : 0 < 2 ^ ((x + 2) * (x + 2)) := by positivity
  rw [ack_three, ack_three, Nat.sub_add_cancel (by nlinarith)]
  rw [pow_add] at c; omega
theorem aux_lem_11896 (m n k : ℕ) : ack (m + 1) (n + k) = (ack m)^[k] (ack (m + 1) n) := by
  induction k with
  | zero => rfl
  | succ k h => rw [← add_assoc, ack_succ_succ, h, Function.iterate_succ_apply']
theorem aux_le_lem_4610 (m : ℕ) {k R : ℕ} (h : 2 * k ≤ R) : (ack (m + 1))^[k] R ≤ ack (m + 2) R := by
  have := aux_lem_11896 (m + 1) (R - k) k
  rw [Nat.sub_add_cancel (by omega)] at this
  refine ((ack_mono_right _).iterate k (le_trans ?_ (ack_le_ack (m₁ := 2) (by omega) le_rfl))).trans this.ge
  rw [ack_two]; omega
theorem aux_le_lem_9566 (k R : ℕ) : aux_sym_9569^[k] R ≤ (ack 3)^[2 * k] R :=
  (aux_sym_4375.iterate_le_of_le (g := (ack 3)^[2]) aux_le_lem_7066 k R).trans (congrFun (Function.iterate_mul _ 2 k) R).ge
theorem aux_lem_28344 {k R : ℕ} (h : 4 * k ≤ R) : aux_sym_9569^[k] R ≤ ack 4 R := (aux_le_lem_9566 k R).trans (aux_le_lem_4610 2 (by omega))
theorem aux_le_lem_3177 (m k R : ℕ) : (ack m)^[k] R ≤ ack (m + 1) (R + k) :=
  ((ack_mono_right m).iterate k (lt_ack_right _ R).le).trans (aux_lem_11896 m R k).ge
theorem aux_le_lem_1168 (k R : ℕ) : aux_sym_9569^[k] R ≤ ack 4 (R + 2 * k) := (aux_le_lem_9566 k R).trans (aux_le_lem_3177 3 _ R)

def aux_sym_10453 {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def aux_sym_5458 {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, aux_sym_10453 R (P.coeff m)

section
open Polynomial
variable {K ι α : Type} [CommRing K] [Fintype ι] {v : ι → K} {B B' R R' : ℕ} {x y z : K}
theorem aux_sym_10453.mono (h : aux_sym_10453 R z) (l : R ≤ R') : aux_sym_10453 R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem aux_lem_6995 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : aux_sym_10453 R (c : K) :=
  ⟨X - C c, X_sub_C_ne_zero c, (natDegree_X_sub_C c).trans_le p, fun i => by
    rcases i with _ | _ | i <;> simp [coeff_X, coeff_C, h, p, -eq_intCast], by simp⟩
theorem aux_lem_18898 (p : 1 ≤ R) : aux_sym_10453 R (0 : K) := by simpa using aux_lem_6995 (K := K) (c := 0) (by simp) p
theorem aux_sym_10453.aux_sym_233 (h : aux_sym_10453 R z) : 1 ≤ R := by
  obtain ⟨P, a, -, c, -⟩ := h
  exact_mod_cast (Int.one_le_abs (leadingCoeff_ne_zero.2 a)).trans (c _)

variable (v B x z) in
def L : Prop := ∃ m : ι → ℤ, ∑ i, (m i).natAbs ≤ B ∧ x = ∑ i, m i * v i
variable (v B z) in
def AuxNs231 : Prop := ∀ i, L v B (z * v i)
theorem L.mono (h : L v B x) (l : B ≤ B') : L v B' x := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem L.add (h : L v B x) (h' : L v B' y) : L v (B + B') (x + y) :=
  let ⟨m, a, b⟩ := h; let ⟨m', a', b'⟩ := h'
  ⟨m + m', (sum_le_sum fun _ _ => Int.natAbs_add_le _ _).trans (sum_add_distrib.trans_le (add_le_add a a')), by
    simp [b, b', add_mul, sum_add_distrib]⟩
theorem L.aux_lem_1546 (c : ℤ) (h : L v B x) : L v (c.natAbs * B) (c * x) :=
  let ⟨m, a, b⟩ := h
  ⟨fun i => c * m i, by simpa only [Int.natAbs_mul, ← mul_sum] using Nat.mul_le_mul_left _ a, by simp [b, mul_sum, mul_assoc]⟩
theorem L.aux_sym_363 (i : ι) : L v 1 (v i) := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by simp [apply_ite Int.natAbs], by simp⟩
theorem L.aux_sym_39 {s : Finset α} {b : α → ℕ} {f : α → K} (h : ∀ a ∈ s, L v (b a) (f a)) : L v (∑ a ∈ s, b a) (∑ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons a s n ih => rw [sum_cons, sum_cons]; exact (h a (mem_cons_self ..)).add (ih fun b m => h b (mem_cons_of_mem m))
theorem L.aux_sym_387 {κ : Type} [Fintype κ] {w : κ → K} (h : L v B' x) (o : ∀ i, L w B (z * v i)) : L w (B' * B) (z * x) := by
  obtain ⟨m, a, rfl⟩ := h
  have := L.aux_sym_39 fun i (_ : i ∈ univ) => (o i).aux_lem_1546 (m i)
  rw [← sum_mul] at this
  simpa only [mul_sum, mul_left_comm z] using this.mono (Nat.mul_le_mul_right _ a)
theorem AuxNs231.aux_decl_100 {s : Finset α} {f : α → K} (h : ∀ a ∈ s, AuxNs231 v B (f a)) : AuxNs231 v (B ^ s.card) (∏ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact fun i => by simpa using L.aux_sym_363 i
  | cons a s n ih =>
    intro i
    rw [prod_cons, card_cons, pow_succ, mul_assoc]
    exact (ih (fun b m => h b (mem_cons_of_mem m)) i).aux_sym_387 (h a (mem_cons_self ..))

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem AuxNs231.aux_sym_10448 {d : ℕ} (o : AuxNs231 v B (d * z)) {i₀ : ι} (e : v i₀ = 1) (d0 : 0 < d) (hd : d ≤ B) (hc : Fintype.card ι ≤ B) :
    aux_sym_10453 (aux_sym_9569 (aux_sym_9569 B)) z := by
  have n0 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  choose m m1 aux_sym_1112 using fun j : Fin (2 * Fintype.card ι) => AuxNs231.aux_decl_100 (s := range j) (fun _ _ => o) i₀
  simp only [prod_const, card_range, e, mul_one] at m1 aux_sym_1112
  obtain ⟨t, t0, k, b⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of fun i j => m j i) (by simp; omega) n0
  have p : ∀ j : Fin (2 * Fintype.card ι), B ^ j.1 ≤ B ^ (2 * B) := fun j => Nat.pow_le_pow_right (by omega) (by omega)
  have n : ‖(Matrix.of fun i j => m j i)‖ ≤ (B ^ (2 * B) : ℕ) := (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    have := ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (m1 j)).trans (p j)
    rw [Matrix.of_apply, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast this
  have b' : ∀ j, (t j).natAbs ≤ 2 * B * B ^ (2 * B) := fun j => by
    have := (norm_le_pi_norm t j).trans b
    rw [Fintype.card_fin, show ((2 * Fintype.card ι : ℕ) : ℝ) - Fintype.card ι = Fintype.card ι by push_cast; ring,
      div_self (by positivity), Real.rpow_one, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs] at this
    have q : (1 : ℝ) ≤ (B ^ (2 * B) : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans (mul_le_mul (Nat.cast_le.2 (Nat.mul_le_mul_left 2 hc)) (max_le q n) (by positivity) (by positivity))
  have s := aux_le_lem_4 B
  have co : ∀ j : Fin (2 * Fintype.card ι), (∑ j, monomial j.1 (t j * d ^ j.1)).coeff j = t j * d ^ j.1 := fun j => by
    simp [coeff_monomial, Fin.val_inj]
  have dg : (∑ j, monomial j.1 (t j * d ^ j.1)).degree < (2 * Fintype.card ι : ℕ) := by
    simpa only [C_mul_X_pow_eq_monomial] using degree_sum_fin_lt fun j => t j * d ^ j.1
  refine ⟨∑ j, monomial j.1 (t j * d ^ j.1), fun z => t0 (funext fun j => ?_),
    (natDegree_le_of_degree_le dg.le).trans (le_trans (by nlinarith) (aux_le_lem_10351 _)), fun i => ?_, ?_⟩
  · simpa [z, d0.ne'] using co j
  · by_cases l : i < 2 * Fintype.card ι
    · rw [show i = (⟨i, l⟩ : Fin _).1 from rfl, co, ← Nat.cast_pow, abs_mul, Nat.abs_cast, ← Int.natCast_natAbs, ← Nat.cast_mul, Nat.cast_le]
      refine (Nat.mul_le_mul (b' _) ((Nat.pow_le_pow_left hd _).trans (p _))).trans
        (le_trans ?_ (aux_sym_32 (a := 2 * B) (b := 4 * B + 1) (by nlinarith) (by nlinarith)))
      rw [mul_assoc, ← pow_add, pow_succ', show 2 * B + 2 * B = 4 * B by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    · rw [coeff_eq_zero_of_degree_lt (dg.trans_le (Nat.cast_le.2 (not_lt.1 l)))]; simp
  · have : ∀ i, ∑ j, (t j : K) * m j i = 0 := fun i => by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrArg (Int.cast : ℤ → K) (congrFun k i)
    simp only [map_sum, aeval_monomial, map_mul, map_pow, map_natCast, eq_intCast, mul_assoc, ← mul_pow, aux_sym_1112, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by simp only [← mul_assoc, ← sum_mul, this, zero_mul]

variable (R) in
def aux_sym_10603 [DecidableEq ι] (c : ι → K) (e : ι → Fin (R + 1)) : K := ∏ k, c k ^ (e k).1
theorem aux_sym_9001 [DecidableEq ι] {c : ι → K} {k : ι} (h : aux_sym_10453 R (c k)) : AuxNs231 (aux_sym_10603 R c) (aux_sym_9569 R) (R ! * c k) := fun e => by
  have u : ∀ i ≤ R, L (aux_sym_10603 R c) 1 (c k ^ i * ∏ j ∈ univ.erase k, c j ^ (e j).1) := fun i l => by
    convert L.aux_sym_363 (v := aux_sym_10603 R c) (Function.update e k ⟨i, by omega⟩) using 1
    rw [aux_sym_10603, ← mul_prod_erase _ _ (mem_univ k), Function.update_self]
    exact congrArg _ (prod_congr rfl fun j m => by rw [Function.update_of_ne (ne_of_mem_erase m)])
  rw [show aux_sym_10603 R c e = _ from (mul_prod_erase _ _ (mem_univ k)).symm, mul_assoc, ← mul_assoc (c k), ← pow_succ']
  rcases (Nat.lt_succ_iff.1 (e k).2).lt_or_eq with l | l
  · simpa using ((u _ l).aux_lem_1546 R !).mono (by simpa using aux_lem_14268 R)
  obtain ⟨P, p0, dg, co, ev⟩ := h
  have aux_sym_9011 : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by have := co i; rwa [← Int.natCast_natAbs, Nat.cast_le] at this
  obtain ⟨q, hq⟩ : P.leadingCoeff ∣ R ! :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 p0)) (aux_sym_9011 _))
  have aux_sym_1323 : q.natAbs ≤ R ^ R :=
    (Nat.le_of_dvd R.factorial_pos (Int.dvd_natCast.1 (Dvd.intro_left _ hq.symm))).trans (Nat.factorial_le_pow R)
  have := (L.aux_sym_39 fun i (m : i ∈ range P.natDegree) => (u (i + (R + 1 - P.natDegree)) (by rw [mem_range] at m; omega)).aux_lem_1546
    (-q * P.coeff i)).mono (B' := aux_sym_9569 R) ((sum_le_card_nsmul _ _ (R ^ R * R) fun i _ => by
      simpa [Int.natAbs_mul] using Nat.mul_le_mul aux_sym_1323 (aux_sym_9011 i)).trans (by
        rw [card_range, smul_eq_mul, ← pow_succ]
        exact (Nat.mul_le_mul_right _ dg).trans ((pow_succ' _ _).ge.trans (aux_sym_32 (by omega) le_rfl))))
  convert this using 1
  rw [aeval_eq_sum_range, sum_range_succ, add_eq_zero_iff_neg_eq] at ev
  have e : (R ! : K) = P.coeff P.natDegree * q := by exact_mod_cast congrArg (Int.cast : ℤ → K) hq
  simp only [zsmul_eq_mul] at ev
  rw [l, e, ← pow_mul_pow_sub (c k) (dg.trans R.le_succ)]
  simp only [pow_add, Int.cast_mul, Int.cast_neg, mul_assoc, ← mul_sum]
  simp only [← mul_assoc, ← sum_mul]
  rw [mul_right_comm _ (q : K), ← ev]; ring
theorem aux_eq_lem_10955 [DecidableEq ι] (c : ι → K) : aux_sym_10603 R c 0 = 1 := by simp [aux_sym_10603]
theorem card_le_lem_15 [DecidableEq ι] (h : Fintype.card ι ≤ R) : Fintype.card (ι → Fin (R + 1)) ≤ aux_sym_9569 R := by
  rw [Fintype.card_fun, Fintype.card_fin]; exact aux_sym_32 (by omega) (by omega)
theorem sum_lem_118 {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_10453 R (f a)) : aux_sym_10453 (aux_sym_9569^[4] R) (∑ a ∈ s, f a) := by
  classical
  refine AuxNs231.aux_sym_10448 (B := aux_sym_9569 (aux_sym_9569 R)) (v := aux_sym_10603 R fun a : s => f a) (fun e => ?_) (aux_eq_lem_10955 _) R.factorial_pos ((aux_lem_14268 R).trans (aux_le_lem_10351 _))
    ((card_le_lem_15 (by simpa using c)).trans (aux_le_lem_10351 _))
  rw [← sum_coe_sort, mul_sum, sum_mul]
  exact (L.aux_sym_39 fun (a : s) _ => aux_sym_9001 (c := fun a : s => f a) (h a.1 a.2) e).mono (by simpa using aux_sym_351 (c.trans (aux_le_lem_10351 R)) le_rfl)
theorem aux_lem_20563 {s : Finset α} {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_10453 R (f a)) : aux_sym_10453 (aux_sym_9569^[4] R) (∏ a ∈ s, f a) := by
  classical
  have := aux_le_lem_10351 R
  have := aux_lem_14268 R
  refine AuxNs231.aux_sym_10448 (B := aux_sym_9569 (aux_sym_9569 R)) (d := R ! ^ s.card) (v := aux_sym_10603 R fun a : s => f a) (fun e => ?_) (aux_eq_lem_10955 _) (by positivity)
    (aux_sym_32 (by omega) (by omega)) ((card_le_lem_15 (by simpa using c)).trans (aux_le_lem_10351 _))
  rw [Nat.cast_pow, ← prod_const, ← prod_mul_distrib, ← prod_coe_sort]
  exact (AuxNs231.aux_decl_100 (fun a _ => aux_sym_9001 (h a.1 a.2)) e).mono (aux_sym_32 (by omega) (by simp; omega))
theorem aux_sym_10453.add (h : aux_sym_10453 R x) (h' : aux_sym_10453 R y) (l : 2 ≤ R) : aux_sym_10453 (aux_sym_9569^[4] R) (x + y) := by
  simpa using sum_lem_118 (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem aux_sym_10453.mul (h : aux_sym_10453 R x) (h' : aux_sym_10453 R y) (l : 2 ≤ R) : aux_sym_10453 (aux_sym_9569^[4] R) (x * y) := by
  simpa using aux_lem_20563 (s := univ) (f := ![x, y]) l fun a _ => by fin_cases a <;> assumption
theorem of_sum_lem_48 {n : ℕ} {c : Fin (n + 1) → K} (l : n + 1 ≤ R) (h : ∀ i, aux_sym_10453 R (c i)) (e : z ^ (n + 1) = -∑ i, c i * z ^ i.1) :
    aux_sym_10453 (aux_sym_9569^[4] R) z := by
  let w : (Fin (n + 1) → Fin (R + 1)) × Fin (n + 1) → K := fun a => z ^ a.2.1 * aux_sym_10603 R c a.1
  have l' := l.trans (aux_le_lem_10351 R)
  refine AuxNs231.aux_sym_10448 (B := aux_sym_9569 (aux_sym_9569 R)) (v := w) (i₀ := 0) (fun ⟨a, j⟩ => ?_) (by simp [w, aux_eq_lem_10955]) R.factorial_pos
    ((aux_lem_14268 R).trans (aux_le_lem_10351 _)) ((Fintype.card_prod _ _).trans_le (aux_sym_351 (card_le_lem_15 (by simpa using l)) (by simpa using l')))
  show L w _ (_ * (_ * _))
  rw [mul_assoc, ← mul_assoc z, ← pow_succ']
  rcases (Nat.lt_succ_iff.1 j.2).lt_or_eq with k | k
  · simpa using ((L.aux_sym_363 (v := w) (a, ⟨j + 1, by omega⟩)).aux_lem_1546 R !).mono (by simpa using (aux_lem_14268 R).trans (aux_le_lem_10351 _))
  · convert ((L.aux_sym_39 fun i (_ : i ∈ univ) => (aux_sym_9001 (h i) a).aux_sym_387 (z := z ^ i.1) fun b => L.aux_sym_363 (v := w) (b, i)).aux_lem_1546 (-1)).mono
      (B' := aux_sym_9569 (aux_sym_9569 R)) (by simpa using aux_sym_351 l' le_rfl) using 1
    simp only [k, e, Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, sum_mul, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
end

section
open Polynomial
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem aux_sym_10453.aux_decl_130 (h : aux_sym_10453 R z) : aux_sym_10453 R z⁻¹ := by
  by_cases z0 : z = 0
  · rwa [z0, inv_zero, ← z0]
  obtain ⟨P, a, b, c, d⟩ := h
  let _ := invertibleOfNonzero z0
  exact ⟨P.reverse, mt reverse_eq_zero.1 a, P.reverse_natDegree_le.trans b, fun i => (coeff_reverse P i).symm ▸ c _,
    (eval₂_reverse_eq_zero_iff _ z P).2 d⟩
theorem of_poly_coeff_lem_11 {p : K[X]} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, aux_sym_10453 R (p.coeff i)) (e : p.eval z = 0) :
    aux_sym_10453 (aux_sym_9569^[8] R) z := by
  have lc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 p0
  rw [eval_eq_sum_range, sum_range_succ] at e
  generalize p.natDegree = n at *
  rcases n with _ | n
  · simp [lc] at e
  refine of_sum_lem_48 (R := aux_sym_9569^[4] R) (c := fun i => (p.coeff (n + 1))⁻¹ * p.coeff i) (d.trans (aux_sym_2349 _ _))
    (fun i => (h _).aux_decl_130.mul (h _) l) ?_
  simp only [mul_assoc, ← mul_sum]
  rw [← sum_range fun i => p.coeff i * z ^ i, eq_neg_of_add_eq_zero_left e, mul_neg, neg_neg, inv_mul_cancel_left₀ lc]
end

section
open MvPolynomial
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {P Q : MvPolynomial σ K}
theorem aux_sym_5458.mono (h : aux_sym_5458 R P) (l : R ≤ R') : aux_sym_5458 R' P := ⟨h.1.trans l, fun m => (h.2 m).mono l⟩
theorem coeff_lem_53 {c : K} (h : aux_sym_10453 R c) (m m' : σ →₀ ℕ) : aux_sym_10453 R ((monomial m c).coeff m') := by
  classical
  rw [coeff_monomial]; split_ifs; exacts [h, aux_lem_18898 h.aux_sym_233]
theorem mvpoly_lem_7 {c : K} (h : aux_sym_10453 R c) : aux_sym_5458 R (C c : MvPolynomial σ K) := ⟨by simp, coeff_lem_53 h _⟩
theorem aux_lem_9780 (l : 1 ≤ R) (i : σ) : aux_sym_5458 R (X i : MvPolynomial σ K) :=
  ⟨(totalDegree_monomial_le _ _).trans (by simpa using l), coeff_lem_53 (by simpa using aux_lem_6995 (K := K) (c := 1) (by simpa using l) l) _⟩
theorem sum_mem_of_finset_lem_68 {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_5458 R (f a)) : aux_sym_5458 (aux_sym_9569^[4] R) (∑ a ∈ s, f a) :=
  ⟨(totalDegree_finsetSum_le fun a m => (h a m).1).trans (aux_sym_2349 _ _), fun m => by
    rw [coeff_sum]; exact sum_lem_118 c fun a k => (h a k).2 m⟩
theorem aux_le_lem_5528 (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  ((monomial_le_degreeOf i k).trans (degreeOf_le_totalDegree P i)).trans h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem card_le_of_mvpoly_lem_16 (h : P.totalDegree ≤ R) : P.support.card ≤ aux_sym_9569 R := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (fun m : σ →₀ ℕ => ⇑m)
    (fun m k => by simpa [Nat.lt_succ_iff] using aux_le_lem_5528 h k) DFunLike.coe_injective.injOn).trans ?_
  simpa using aux_sym_32 (a := R + 1) (b := Fintype.card σ) (x := R) (by omega) (by omega)
theorem prod_mem_of_mvpoly_finset_lem {s : Finset α} {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, aux_sym_5458 R (f a)) :
    aux_sym_5458 (aux_sym_9569^[8] R) (∏ a ∈ s, f a) := by
  classical
  have := aux_le_lem_10351 R
  refine ⟨((totalDegree_finsetProd _ _).trans (sum_le_card_nsmul _ _ R fun a m => (h a m).1)).trans
    ((aux_sym_351 c le_rfl).trans (aux_lem_25700 (k := 1) (by omega) R)), fun m => ?_⟩
  rw [← prod_coe_sort, prod_congr rfl fun (a : s) _ => (f a).as_sum, prod_univ_sum, coeff_sum]
  refine sum_lem_118 (R := aux_sym_9569^[4] R) (le_trans ?_ (aux_lem_25700 (k := 2) (by omega) R)) fun g _ => ?_
  · rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ (aux_sym_9569 R) fun a _ => card_le_of_mvpoly_lem_16 n (h a.1 a.2).1).trans (aux_sym_32 (x := aux_sym_9569 R) (by omega) (by simp; omega))
  · rw [← monomial_sum_prod]
    exact coeff_lem_53 (aux_lem_20563 (by simpa using c) fun a _ => (h a.1 a.2).2 _) _ _
theorem aux_sym_5458.mul (h : aux_sym_5458 R P) (h' : aux_sym_5458 R Q) (l : 2 ≤ R) : aux_sym_5458 (aux_sym_9569^[8] R) (P * Q) := by
  simpa using prod_mem_of_mvpoly_finset_lem n (s := univ) (f := ![P, Q]) l fun a _ => by fin_cases a <;> assumption
theorem of_mvpoly_card_lem_12 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, aux_sym_5458 R (f i)) (t : aux_sym_5458 R T) : aux_sym_5458 (aux_sym_9569^[28] R) (bind₁ f T) := by
  rw [T.as_sum, map_sum]
  refine sum_mem_of_finset_lem_68 (R := aux_sym_9569^[24] R) ((card_le_of_mvpoly_lem_16 n' t.1).trans (aux_lem_25700 (k := 1) (by omega) R)) fun d m => ?_
  rw [bind₁_monomial]
  refine aux_sym_5458.mul (R := aux_sym_9569^[16] R) (n.trans (aux_sym_2349 _ _)) (mvpoly_lem_7 ((t.2 d).mono (aux_sym_2349 _ _))) (prod_mem_of_mvpoly_finset_lem (R := aux_sym_9569^[8] R) (n.trans (aux_sym_2349 _ _))
    (((card_le_univ _).trans n').trans (aux_sym_2349 _ _)) fun i _ => ?_) (l.trans (aux_sym_2349 _ _))
  simpa only [prod_const, card_range] using prod_mem_of_mvpoly_finset_lem n (s := range (d i)) (by simpa using aux_le_lem_5528 t.1 m i) fun _ _ => h i
end

end aux_sym_4729.AuxNs924
