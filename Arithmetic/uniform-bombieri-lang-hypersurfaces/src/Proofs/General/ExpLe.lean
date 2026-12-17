import Proofs.General.AuxLemmas160
import Proofs.Computability.Computable38

namespace aux_sym_5167.E
open aux_sym_349 aux_sym_4157

namespace AuxNs6786

theorem aux_le_lem_8774 (h y c : ℕ) : aux_sym_8097 h y + c ≤ aux_sym_8097 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ aux_sym_8097 h y := Nat.two_pow_pos _
    rw [aux_sym_8097, pow_add]
    nlinarith

theorem aux_lem_28060 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : aux_sym_8097 h y ≤ aux_sym_8097 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (aux_le_lem_8774 h y c)

theorem aux_le_lem_8039 (h y : ℕ) : y ≤ aux_sym_8097 h y := by
  simpa using (Nat.le_add_left y _).trans (aux_le_lem_8774 h 0 y)

def AuxNs1162 (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ aux_sym_8097 h (y + c)

variable {h y c c' a b : ℕ}

theorem AuxNs1162.mono (ha : AuxNs1162 h y c a) (hc : c ≤ c') : AuxNs1162 h y c' a :=
  ha.trans (aux_lem_28060 (h + 2) (Nat.add_le_add_left hc y))
theorem AuxNs1162.aux_sym_224 (ha : AuxNs1162 h y c a) (hb : b ≤ a) : AuxNs1162 h y c b := hb.trans ha
theorem aux_lem_13695 (ha : a ≤ 2 ^ (y + c)) : AuxNs1162 h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (aux_le_lem_8039 (h + 1) _))
theorem aux_lem_2205 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : AuxNs1162 h y 0 a :=
  aux_lem_13695 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem AuxNs1162.pow (ha : AuxNs1162 h y c a) (e : ℕ) : AuxNs1162 h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (aux_le_lem_8774 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem AuxNs1162.mul (ha : AuxNs1162 h y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 h y (max c c' + 2) (a * b) :=
  (AuxNs1162.pow (a := 2 ^ 2 ^ aux_sym_8097 h (y + max c c')) le_rfl 2).aux_sym_224
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem AuxNs1162.add (ha : AuxNs1162 h y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 h y (max c c' + 2) (a + b) := by
  refine (AuxNs1162.pow (a := 2 ^ 2 ^ aux_sym_8097 h (y + max c c')) le_rfl 2).aux_sym_224
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem AuxNs1162.exp (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem AuxNs1162.up (ha : AuxNs1162 h y c a) : AuxNs1162 (h + 1) y c a := ha.exp.aux_sym_224 Nat.lt_two_pow_self.le
theorem AuxNs1162.aux_lem_612 (ha : AuxNs1162 (h + 1) y c a) (hb : AuxNs1162 h y c' b) : AuxNs1162 (h + 1) y (max c c' + 2) (a ^ b) :=
  (AuxNs1162.mul (a := 2 ^ 2 ^ aux_sym_8097 h (y + c)) le_rfl hb).exp.aux_sym_224
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem AuxNs1162.aux_sym_4025 (ha : AuxNs1162 h y c a) : AuxNs1162 h (y + c) 0 a := ha
theorem AuxNs1162.aux_lem_17334 (ha : AuxNs1162 h (y + c) c' a) : AuxNs1162 h y (c + c') a := by
  rwa [AuxNs1162, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : AuxNs1162 h y 0 k)
include hy hk

theorem aux_lem_13562 : AuxNs1162 h y 30 (aux_sym_10515 k) := by
  have n := @aux_lem_2205 h y hy
  have aux_sym_5336 := hk.add (n 1)
  have aux_sym_5555 := hk.add (n 2)
  exact (((n 32).mul (aux_sym_5336.pow 2)).mul (((((n 128).mul (aux_sym_5555.pow 2)).mul (aux_sym_5555.pow 5)).add ((n 16).mul (aux_sym_5555.pow 5))).add
    ((n 16).mul (aux_sym_5336.pow 3)))).mono (by decide)

theorem aux_lem_29703 : AuxNs1162 (h + 1) y 80 (aux_sym_5792.aux_decl_896 k) := by
  have n₀ := @aux_lem_2205 h y hy
  have n := @aux_lem_2205 (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).aux_lem_612 b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).aux_lem_612 ((n₀ 25).add b₀)).mul (E.aux_lem_612 (b₀.add (n₀ 2)))).aux_lem_612 ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.aux_lem_612 ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem aux_lem_29488 : AuxNs1162 (h + 3) y 100 (aux_decl_915 aux_sym_5792.aux_decl_896 aux_decl_982 k) := by
  have n := @aux_lem_2205 (h + 1) y hy
  have D := (aux_lem_29703 (le_add_right hy) ((aux_lem_2205 hy 20).mul (hk.pow 4)).aux_sym_4025).aux_lem_17334
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem aux_lem_15451 : AuxNs1162 (h + 6) y 130 (aux_sym_9577 k) := by
  have n := @aux_lem_2205 (h + 6) y hy
  have S : AuxNs1162 (h + 3) y 12 (aux_sym_10514.aux_sym_5464 (1000 * k ^ 8)) :=
    (((aux_lem_2205 hy 1000).mul (hk.pow 8)).add (aux_lem_2205 hy 4)).exp.exp.exp.mono (by decide)
  have M := (aux_lem_29488 (le_add_right hy) S.aux_sym_4025).aux_lem_17334
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem aux_le_lem_8394 (S N : ℕ) : AuxNs306.auxDef_827 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [AuxNs306.auxDef_827]
  | succ S ih =>
    rw [AuxNs306.auxDef_827, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [AuxNs306.aux_sym_3303, AuxNs306.auxDef_827]
    nlinarith

theorem aux_lem_11598 (d t : ℕ) : AuxNs1162 7 (aux_sym_9989 AuxNs306.aux_decl_149 d t) 300 (aux_sym_2105 d t) := by
  have e : aux_sym_9989 AuxNs306.aux_decl_149 d t = 100 * aux_sym_9056 d t := by rw [aux_sym_9989, aux_sym_9056, AuxNs306.aux_eq_lem_6356]; ring
  have h1 := aux_le_lem_6752 d t
  have h2 := aux_le_lem_5011 d t
  rw [aux_sym_2105, auxDef_7946, auxDef_12660, aux_sym_5446]
  generalize aux_sym_9989 AuxNs306.aux_decl_149 d t = l at e ⊢
  generalize aux_sym_9056 d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @aux_lem_2205 0 l hy
  have n := @aux_lem_2205 1 l hy
  have L : AuxNs1162 0 l 0 l := aux_lem_13695 Nat.lt_two_pow_self.le
  have R : AuxNs1162 0 l 0 r := L.aux_sym_224 (by omega)
  have D : AuxNs1162 0 l 0 d := L.aux_sym_224 (by omega)
  have m0 : 2 * AuxNs306.auxDef_1065 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [AuxNs306.auxDef_1065, AuxNs306.aux_sym_8287, AuxNs306.aux_sym_10347, pow_succ]
    omega
  have M : AuxNs1162 0 l 8 (AuxNs306.auxDef_1065 l) := aux_lem_13695 (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : AuxNs1162 0 l 8 (2 ^ (2 * AuxNs306.auxDef_1065 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : AuxNs1162 1 l 30 (AuxNs306.auxDef_11609 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (AuxNs306.aux_sym_10311 + 2) (by decide))))).add (n₀ 1)).up.aux_lem_612 S).aux_sym_224 (aux_le_lem_8394 _ _)).mono
      (by decide)
  have K : AuxNs1162 1 l 40 (aux_sym_5822 d r AuxNs306.aux_decl_149 l (AuxNs306.auxDef_1065 l) (AuxNs306.auxDef_11609 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ AuxNs306.aux_decl_149 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).aux_lem_612 (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (aux_lem_13562 (le_add_right hy) K.aux_sym_4025).aux_lem_17334
  have B := (aux_lem_15451 (le_add_right hy) O.aux_sym_4025).aux_lem_17334
  have C : AuxNs1162 0 l 20 (r * F.auxDef_4394 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @aux_lem_2205 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem aux_le_lem_221 (d t : ℕ) : aux_sym_9989 AuxNs306.aux_decl_149 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : aux_sym_9989 AuxNs306.aux_decl_149 d t = 8800 * (2 ^ d * (t + 2)) := by rw [aux_sym_9989, AuxNs306.aux_eq_lem_6356]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end AuxNs6786
open AuxNs6786

theorem aux_le_lem_4299 (d n : ℕ) : aux_sym_2105 d n ≤ aux_sym_8097 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (aux_lem_11598 d n) (aux_lem_28060 9 ((Nat.add_le_add_left (by decide) _).trans (aux_le_lem_221 d n)))

theorem aux_le_lem_1045 (n : ℕ) : AuxNs187 n ≤ aux_sym_8097 10 (2 ^ 15 * (n + 2)) := by
  have h3 : AuxNs1162 8 (aux_sym_9989 AuxNs306.aux_decl_149 1 n) 2 3 := aux_lem_13695 (by rw [pow_add]; have := Nat.two_pow_pos (aux_sym_9989 AuxNs306.aux_decl_149 1 n); omega)
  exact le_trans ((h3.aux_lem_612 (aux_lem_11598 1 n)).mono (c' := 302) (by decide)) (aux_lem_28060 10 (aux_le_lem_221 1 n))

theorem aux_lem_18851 (h : ∀ d n : ℕ, aux_sym_6738 d (1 / (n + 1)) (aux_sym_2105 d n)) : auxDef_5742 := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_4299 d n)) (zero_le_one.trans (aux_le_lem_4573 F))))

theorem aux_lem_2507 (h : ∀ n : ℕ, NaturalInequalityAtInternal (1 / (n + 1)) (AuxNs187 n)) : auxDef_7864 := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_1045 n)) (by positivity))

end aux_sym_5167.E
