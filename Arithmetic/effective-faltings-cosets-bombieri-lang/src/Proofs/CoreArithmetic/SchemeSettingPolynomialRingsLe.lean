module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open Encodable Arithmetic2.V.EffectiveForm

private lemma polynomial_rings_le_lem_1486 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {x y b : ℕ} (hx : x ≤ b + 2)
    (hy : y ≤ b + 2) : x ^ y ≤ G b :=
  calc x ^ y ≤ (b + 2) ^ y := Nat.pow_le_pow_left hx y
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) hy
    _ ≤ G b := hG.2 b

private lemma polynomial_rings_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  calc b + 2 = (b + 2) ^ 1 := (pow_one _).symm
    _ ≤ G b := polynomial_rings_le_lem_1486 hG le_rfl (by omega)

private lemma core_arithmetic_le_lem_3562 {α β : Type*} [Encodable α] [Encodable β] {P : ℕ} (a : α)
    (b : β) (ha : encode a + 2 ≤ P) (hb : encode b + 2 ≤ P) : encode (a, b) + 2 ≤ P ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have hm : max (encode a) (encode b) ≤ P - 2 := max_le (by omega) (by omega)
  set m := max (encode a) (encode b)
  have hsq : (m + 1) ^ 2 + 1 ≤ (m + 2) ^ 2 := by nlinarith
  calc Nat.pair (encode a) (encode b) + 2 ≤ (m + 2) ^ 2 := by omega
    _ ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2

private lemma abs_le_lem_670 {α : Type*} [Encodable α] {P : ℕ} (hP : 2 ≤ P) :
    ∀ (L : ℕ) (l : List α), l.length ≤ L → (∀ a ∈ l, encode a + 2 ≤ P) →
      encode l + 2 ≤ P ^ 3 ^ L
  | L, [], _, _ => by
    rw [encode_list_nil]
    calc 0 + 2 ≤ P := by omega
      _ ≤ P ^ 3 ^ L := Nat.le_self_pow (by positivity) P
  | 0, _ :: _, h, _ => by simp at h
  | L + 1, a :: l, h, hl => by
    have hQ := abs_le_lem_670 hP L l (by simp at h; omega) fun b hb => hl b (by simp [hb])
    have ha : encode a + 2 ≤ P ^ 3 ^ L :=
      (hl a (by simp)).trans (Nat.le_self_pow (by positivity) P)
    have h2 := core_arithmetic_le_lem_3562 a l ha hQ
    rw [encode_prod_val] at h2
    rw [encode_list_cons, pow_succ, pow_mul]
    set Q := P ^ 3 ^ L
    have h_le_hyp_5894 : 2 ≤ Q := by omega
    have h3 : Q ^ 2 + 1 ≤ Q ^ 3 := by nlinarith
    omega

theorem core_arithmetic_eq_lem_11286 : IsArtinGaloisEqPred758 := by
  intro G G' hL g a n w hlen hw
  have hG := hL.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, N = fun k => G^[k] g := ⟨_, rfl⟩
  have hmono : Monotone N := by
    rw [hN]
    exact hG.1.monotone_iterate_of_le_map (by have := polynomial_rings_le_lem_1586 hG g; omega)
  have hsucc : ∀ k, N (k + 1) = G (N k) := fun k => by
    rw [hN]
    exact Function.iterate_succ_apply' G k g
  have hN1 : g + 2 ≤ N 1 := by
    have e : N 1 = G g := by rw [hN]; rfl
    rw [e]
    exact polynomial_rings_le_lem_1586 hG g
  have IsSumExistsPred28 : ∀ k, 1 ≤ k → g + 2 ≤ N k := fun k hk => hN1.trans (hmono hk)
  have hsq : ∀ P k, P ≤ N k → P ^ 2 ≤ N (k + 1) := fun P k hP => by
    rw [hsucc]
    exact polynomial_rings_le_lem_1486 hG (by omega) (by omega)
  have h_finrank_hyp_4 : ∀ P L k, 1 ≤ k → P ≤ N k → L ≤ N k → P ^ 3 ^ L ≤ N (k + 2) := by
    intro P L k hk hP h_eq_hyp_8506
    have h3 : 3 ^ L ≤ N (k + 1) := by
      rw [hsucc]
      exact polynomial_rings_le_lem_1486 hG (by have := IsSumExistsPred28 k hk; omega) (by omega)
    have hP' : P ≤ N (k + 1) := hP.trans (hmono (Nat.le_succ k))
    rw [show k + 2 = k + 1 + 1 from rfl, hsucc]
    exact polynomial_rings_le_lem_1486 hG (by omega) (by omega)
  have hidx : ∀ l : List ℕ, l.length ≤ g → (∀ i ∈ l, i ≤ g) → encode l + 2 ≤ N 3 := by
    intro l hl hi
    have h := abs_le_lem_670 (P := N 1) (by omega) g l hl fun i hi' => by
      rw [encode_nat]
      have := hi i hi'
      omega
    exact h.trans (h_finrank_hyp_4 _ _ 1 le_rfl le_rfl (by omega))
  have h_step_hyp_18768 : ∀ m : Bool × List ℕ, m.2.length ≤ g → (∀ i ∈ m.2, i ≤ g) →
      encode m + 2 ≤ N 4 := by
    rintro ⟨b, l⟩ hl hi
    have hb : encode b + 2 ≤ N 3 := by
      have : encode b ≤ 1 := by cases b <;> simp [encode_true, encode_false]
      have h3 : N 2 + 2 ≤ N 3 := (polynomial_rings_le_lem_1586 hG (N 2)).trans_eq (hsucc 2).symm
      have h2 : g + 2 ≤ N 2 := IsSumExistsPred28 2 (by norm_num)
      omega
    exact (core_arithmetic_le_lem_3562 b l hb (hidx l hl hi)).trans (hsq _ 3 le_rfl)
  have h2g : 2 ^ g ≤ N 4 := by
    have e : N 1 = G g := by rw [hN]; rfl
    have : 2 ^ g ≤ N 1 := by
      rw [e]
      exact polynomial_rings_le_lem_1486 hG (by omega) (by omega)
    exact this.trans (hmono (by norm_num))
  have val_fld_5996 : 2 ≤ N 4 := by have := IsSumExistsPred28 4 (by norm_num); omega
  have h_le_hyp_9180 : g + 2 ≤ N 6 := IsSumExistsPred28 6 (by norm_num)
  have hp : ∀ p ∈ w, encode p + 2 ≤ N 6 := by
    intro p h_eq_hyp_6708
    obtain ⟨matrix_linear_eq_lem_8968, matrix_linear_eq_lem_7668⟩ := hw p h_eq_hyp_6708
    have h := abs_le_lem_670 (P := N 4) val_fld_5996 (2 ^ g) p matrix_linear_eq_lem_8968 fun m hm =>
      h_step_hyp_18768 m (matrix_linear_eq_lem_7668 m hm).1 (matrix_linear_eq_lem_7668 m hm).2
    exact h.trans (h_finrank_hyp_4 _ _ 4 (by norm_num) le_rfl h2g)
  have hwl : encode w + 2 ≤ N 8 := by
    have h := abs_le_lem_670 (P := N 6) (by omega) g w (by omega) hp
    exact h.trans (h_finrank_hyp_4 _ _ 6 (by norm_num) le_rfl (by omega))
  have hn : encode n + 2 ≤ N 8 := by
    rw [encode_nat]
    have := IsSumExistsPred28 8 (by norm_num)
    omega
  have h_step_hyp_41738 : encode (n, w) + 2 ≤ N 9 :=
    (core_arithmetic_le_lem_3562 n w hn hwl).trans (hsq _ 8 le_rfl)
  have ha : encode a + 2 ≤ N 9 := by
    rw [encode_nat]
    have := IsSumExistsPred28 9 (by norm_num)
    omega
  have core_arithmetic_eq_lem_7230 : encode (a, n, w) + 2 ≤ N 10 :=
    (core_arithmetic_le_lem_3562 a (n, w) ha h_step_hyp_41738).trans (hsq _ 9 le_rfl)
  calc encode (a, n, w) ≤ N 10 := by omega
    _ ≤ N 99 := hmono (by norm_num)
    _ ≤ G' g := by
      rw [hN]
      exact hL.2 g

end Arithmetic2.V.SchemeSetting
