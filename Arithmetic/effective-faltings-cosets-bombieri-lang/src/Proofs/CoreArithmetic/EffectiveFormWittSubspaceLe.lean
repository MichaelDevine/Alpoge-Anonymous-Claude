module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

namespace Arithmetic2.V.EffectiveForm
variable {G G' : ℕ → ℕ}

namespace CoreArithmeticNs3170

theorem witt_subspace_le_lem_236 (h : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem core_arithmetic_le_lem_36 (h : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by have := h.witt_subspace_le_lem_236 b; omega

theorem artin_galois_le_lem_3310 (h : CoreArithmeticNs3170 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; have := h.core_arithmetic_le_lem_36 (G^[i] b); omega

theorem core_arithmetic_le_lem_262 (h : CoreArithmeticNs3170 G) (i b : ℕ) : b ≤ G^[i] b := le_trans (Nat.le_add_right _ _) (h.artin_galois_le_lem_3310 i b)

theorem core_arithmetic_le_lem_2330 (h : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.core_arithmetic_le_lem_262 k b'))

theorem up (h : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b := hx.trans (h.core_arithmetic_le_lem_2330 hij le_rfl)

theorem core_arithmetic_le_lem_5132 (h : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (h.2 _)

theorem artin_galois_le_of_nat_deg_lem (h : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  h.core_arithmetic_le_lem_5132 (by omega) (by omega)

theorem core_arithmetic_le_lem_770 (h : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : 2 ^ x ≤ G^[i + 1] b :=
  h.core_arithmetic_le_lem_5132 (by omega) (by omega)

theorem tensor_liouville_le_lem_8 (h : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (h.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem log_le_lem_14 (h : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (h.core_arithmetic_le_lem_5132 (i := i) (b := b) (y := 2) le_rfl (by omega))

theorem core_arithmetic_le_lem_62 (h : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.artin_galois_le_of_nat_deg_lem hx hx)

theorem abelian_heights_le_lem_2 (h : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem core_arithmetic_le_lem_6198 (h : CoreArithmeticNs3170 G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.core_arithmetic_le_lem_2330 le_rfl hx

theorem core_arithmetic_le_lem_2840 (h : CoreArithmeticNs3170 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := le_trans (by norm_num) (h.core_arithmetic_le_lem_5132 (i := 0) (b := b) (x := 2) (y := 2) (by omega) (by omega))
  exact le_trans (by norm_num) (h.core_arithmetic_le_lem_5132 (i := 1) (b := b) (x := 6) (y := 6) (by omega) (by omega))

theorem core_arithmetic_le_lem_134 (h : CoreArithmeticNs3170 G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.artin_galois_le_of_nat_deg_lem (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)) (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b))

theorem iterate (h : CoreArithmeticNs3170 G) {i : ℕ} (hi : 0 < i) : CoreArithmeticNs3170 G^[i] :=
  ⟨h.1.iterate i, fun b => (h.2 b).trans (h.core_arithmetic_le_lem_2330 (i := 1) hi le_rfl)⟩

theorem core_arithmetic_le_lem_3712 (h : CoreArithmeticNs3170 G) {n b : ℕ} (hn : n ≤ G^[99] b) : G^[n] b ≤ jump G b := h.core_arithmetic_le_lem_2330 hn le_rfl

theorem core_arithmetic_le_lem_926 (h : CoreArithmeticNs3170 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  h.core_arithmetic_le_lem_3712 (h.up (h.artin_galois_le_of_nat_deg_lem (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b))
    (le_trans (by omega) (h.core_arithmetic_le_lem_2840 b))) (by norm_num))

theorem core_arithmetic_le_lem_3312 (h : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ jump G b := h.core_arithmetic_le_lem_926 (i := 0) (by norm_num) b

theorem jump (h : CoreArithmeticNs3170 G) : CoreArithmeticNs3170 (jump G) :=
  ⟨fun _ _ hb => h.core_arithmetic_le_lem_2330 (h.core_arithmetic_le_lem_2330 le_rfl hb) hb, fun b => (h.2 b).trans (h.core_arithmetic_le_lem_3312 b)⟩

theorem abs_le_lem_2052 (h : CoreArithmeticNs3170 G) (i : ℕ) : CoreArithmeticNs3170 (EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.jump

theorem core_arithmetic_le_lem_2706 (h : CoreArithmeticNs3170 G) (i j b : ℕ) : EffectiveForm.jump^[i] G b ≤ EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.abs_le_lem_2052 _).core_arithmetic_le_lem_3312 b)

theorem core_arithmetic_le_lem_4228 (h : CoreArithmeticNs3170 G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_succ_self).trans (h.core_arithmetic_le_lem_6198 k (ih fun j hj => hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem core_arithmetic_le_lem_1724 (h : CoreArithmeticNs3170 G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b) (h₀ : x 0 ≤ G^[99] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) : G^[99] (x n) ≤ EffectiveForm.jump G b := by
  refine (h.core_arithmetic_le_lem_6198 99 (h.core_arithmetic_le_lem_4228 99 h₀ hx)).trans (h.core_arithmetic_le_lem_3712 ?_)
  have h₁ : n + 2 ≤ G^[98] b := h.log_le_lem_14 hn (h.up (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)) (by norm_num))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.tensor_liouville_le_lem_8 (h.up (le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 b)) (by norm_num)) h₁
  omega

theorem core_arithmetic_le_lem_572 (h : CoreArithmeticNs3170 G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) : Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b => by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem discr_log_abs_le_lem_54 (h : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.core_arithmetic_le_lem_2330 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl
end CoreArithmeticNs3170

theorem Lift.le (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b := (h.1.up hx hi).trans (h.2 b)

theorem CoreArithmeticNs78.lift {i : ℕ} (h : CoreArithmeticNs78 (i + 1) G G') : Lift G G' :=
  ⟨h.1, fun b => (h.1.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b).trans
    ((h.1.core_arithmetic_le_lem_2706 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

theorem core_arithmetic_eq_lem_4820 : IsPolynomialRingsLePred138 := fun _ h =>
  ⟨h.core_arithmetic_le_lem_36, fun i => h.iterate i.succ_pos, h.jump, fun _ _ _ _ => h.core_arithmetic_le_lem_2330, fun _ _ _ _ hx hy =>
    ⟨h.log_le_lem_14 hx hy, h.tensor_liouville_le_lem_8 hx hy, h.artin_galois_le_of_nat_deg_lem hx hy, h.core_arithmetic_le_lem_770 hx, h.core_arithmetic_le_lem_62 hx, h.abelian_heights_le_lem_2 hx⟩, h.core_arithmetic_le_lem_134,
    fun _ _ _ => h.core_arithmetic_le_lem_1724, fun i _ hij => h.core_arithmetic_le_lem_572 i (h.discr_log_abs_le_lem_54 hij), fun _ hi => h.core_arithmetic_le_lem_926 hi,
    fun i j => ⟨h, h.core_arithmetic_le_lem_2706 i j⟩, fun _ _ hj => ⟨hj.lift, h.jump, hj.2⟩⟩

end Arithmetic2.V.EffectiveForm
