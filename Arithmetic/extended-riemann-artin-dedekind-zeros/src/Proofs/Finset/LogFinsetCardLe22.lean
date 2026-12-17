module

public import Proofs.Finset.FinsetCardProd4
import Proofs.Finset.LogFinsetCardLt4

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1489

variable {V : Val} {aux_sym_2504 : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma aux_decl_214 (H : aux_sym_2901 x c c₂ C) (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (aux_sym_822 : c ≤ x)
    (h_step_13096 : 1 ≤ c₂) {k w Λ R : ℕ} {p : AuxNs6451} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.aux_sym_2) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    aux_sym_6360 (x ^ r * w) ≤ Λ → aux_sym_207 aux_sym_2504 T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    aux_sym_207 aux_sym_2504 T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans aux_sym_822
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have aux_sym_9577 : aux_sym_207 aux_sym_2504 T h i p U N τ w := by simpa using B
    refine aux_sym_207.mono aux_sym_9577 ?_ (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT aux_sym_6589 hR hΛ B
    have h_step_9326 := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have h_step_9377 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (aux_le_lem_1915 h_step_9377).trans hΛ
    have aux_sym_514 : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ h_step_13096
    have h_step_2433 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have h_step_51284 := (Nat.le_mul_of_pos_left _ x1).trans h_step_2433
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N h_step_13096))
      (aux_sym_6589.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ aux_sym_822).trans h_step_2433)) hlg
      (by convert B using 1 <;> ring)
    have J := H V aux_sym_2504 T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N aux_sym_514).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans h_step_9326))
      (hn.mul_left _) (hn'.trans h_step_9326) (hU.trans (Nat.le_mul_of_pos_left U aux_sym_514))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (aux_sym_6589.trans (Nat.mul_le_mul_left _ h_step_9326))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) h_step_51284) hlg
    have := Nat.mul_le_mul_left x h_step_51284
    refine aux_sym_207.mono J ?_ (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578, aux_sym_9877, add_one_mul]; omega

def aux_sym_4544 (C : ℕ) : ℕ := 5 * C + 60

lemma aux_le_lem_6463 {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ aux_sym_4544 C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold aux_sym_4544
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma aux_lem_27404 (H : aux_sym_2901 x c c₂ C) (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (aux_sym_822 : c ≤ x)
    (xC : x ≤ C)
    (h_step_13096 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : AuxNs6451} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ aux_sym_4544 C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.aux_sym_2) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (h_step_37502 : T ≤ N)
    (aux_sym_6589 : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (aux_sym_4544 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : aux_sym_6360 (x ^ r * w) ≤ Λ)
    (B : aux_sym_5273 aux_sym_2504 T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (aux_sym_4544 C * k)) :
    aux_sym_207 aux_sym_2504 T h i (p + aux_sym_6869 K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have aux_sym_6643 : 0 < w := by have := E.2.2.2.1; omega
  have h_step_25883 : 0 < Λ := (aux_le_lem_3930 _).trans hΛ
  have aux_sym_10729 := aux_sym_207.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (aux_sym_5273.aux_decl_11 (k := 2 * k) B le_rfl hw')
    (by simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578]; omega)
    (aux_lem_27978 E.1 (by omega) (by simp only [aux_eq_lem_4027]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left aux_sym_822 r)).trans
    ((Nat.le_mul_of_pos_right _ aux_sym_6643).trans (Eq.trans_le (by ring) hR))
  have I := aux_decl_214 H E c1 aux_sym_822 h_step_13096 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [aux_eq_lem_4027]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) h_step_37502 aux_sym_6589 hR hΛ aux_sym_10729
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 h_step_25883)
  have := Nat.le_mul_of_pos_left R h_step_25883
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C h_step_25883)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine aux_sym_207.mono I ?_ (aux_lem_27978 E.1 hi (by simp only [aux_eq_lem_4027, aux_sym_6869]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [AuxNs6451.Le, aux_eq_lem_4027, aux_eq_lem_7509, aux_eq_lem_9949, aux_eq_lem_12692, aux_eq_lem_14578, aux_sym_6869]; omega

lemma of_log_lem_4 (H : AuxNs5263 x C C') (E : auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (aux_sym_3759 : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (aux_sym_6589 : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : aux_sym_6360 (x ^ l * w) ≤ Λ) :
    aux_sym_207 aux_sym_2504 T h i (aux_sym_6869 K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have aux_sym_7725 : 10 ^ 8 ≤ T := E.2.2.1
  have h_step_35146 := Nat.le_pow_clog one_lt_two N
  have h_step_47642 := AuxNs5106.log_le_lem_329 aux_sym_3759
  have aux_sym_9068 := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have aux_sym_3543 := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W h_step_47642)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V aux_sym_2504 T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL h_step_35146
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (aux_sym_6589.trans (by gcongr))
    ((Nat.mul_le_mul_left C' aux_sym_3543).trans hT)
  rw [← hX] at J
  have h_step_25883 : 0 < Λ := (aux_le_lem_3930 _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) aux_sym_3543) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) aux_sym_3543).trans
    (Nat.le_mul_of_pos_right _ h_step_25883)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine aux_sym_207.mono J ?_ (aux_lem_27978 E.1 hi (by simp only [aux_sym_6869]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [AuxNs6451.Le, auxDef_11363, aux_sym_6869]; omega

end AuxNs1489
end
end aux_sym_4249.AuxNs385
