module
public import Proofs.Finset.LogFinsetCardLt4

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5106
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
noncomputable section

variable {V : Val} {aux_sym_2504 : Frame} {T h i N N' τ u v : ℕ}

lemma aux_sym_648 (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (h2 : 16 * N' ≤ 2 ^ T) (hu : (τ + T) ^ 12 ≤ u)
    (aux_sym_6589 : N' * u ≤ v) (hv' : v ≤ 2 ^ T) : ∃ W k, k ≤ T / 4 + 4 ∧ W * 2 ^ k ≤ 24576 * N' ∧ ∀ p : AuxNs6451,
      aux_sym_2504.Flat i (i + p.aux_sym_2) h → aux_sym_207 aux_sym_2504 T h i p W (2 ^ k) k u →
      aux_sym_9382 aux_sym_2504 T h i (p + ⟨0, 10 ^ 19 * v, 10 ^ 19 * v, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog 2 (16 * N') := ⟨_, rfl⟩
  have hN' : 0 < N' := by have := Nat.one_le_two_pow (n := T / 2 + 1); omega
  have m1 : 16 * N' ≤ 2 ^ m := hm ▸ Nat.le_pow_clog (by norm_num) _
  have aux_sym_1112 : 2 ^ m ≤ 32 * N' := by have := log_le_lem_329 (a := 16 * N') (by omega); rw [hm]; omega
  have aux_sym_4469 : m ≤ T := hm ▸ Nat.clog_le_of_le_pow h2
  obtain ⟨η, hη⟩ : ∃ η, η = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (η + 3) / 2 := ⟨_, rfl⟩
  have e1 : 2 ^ (2 * η) ≤ 64 * N' := by
    have : 2 ^ (2 * η) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have e2 : 16 * N' ≤ 2 ^ (2 * η) := m1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have aux_sym_7858 : 2 ^ (2 * θ) ≤ 8 * 2 ^ η := by
    calc 2 ^ (2 * θ) ≤ 2 ^ (η + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 8 * 2 ^ η := by rw [pow_add]; ring
  have aux_sym_755 : 3 * 2 ^ η ≤ 2 ^ (2 * θ) :=
    calc 3 * 2 ^ η ≤ 2 ^ (η + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_33972 : 2 ^ (2 * η) = 2 ^ η * 2 ^ η := by rw [two_mul, pow_add]
  have h_step_19337 : 2 ^ (2 * θ) = 2 ^ θ * 2 ^ θ := by rw [two_mul, pow_add]
  have aux_sym_10069 : 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 3072 * N' :=
    calc 6 * 2 ^ η * 2 ^ (2 * θ) ≤ 6 * 2 ^ η * (8 * 2 ^ η) := Nat.mul_le_mul_left _ aux_sym_7858
      _ = 48 * 2 ^ (2 * η) := by rw [h_step_33972]; ring
      _ ≤ 3072 * N' := by omega
  have tags : ∀ a, a ≤ 3 * T → a ^ 5 ≤ u := fun a ha =>
    calc a ^ 5 ≤ (T * T) ^ 5 := Nat.pow_le_pow_left (ha.trans (Nat.mul_le_mul_right T (by omega))) 5
      _ = T ^ 10 := by ring
      _ ≤ (τ + T) ^ 12 := (Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ u := hu
  refine ⟨3 * (2 * 2 ^ η) * (2 * 2 ^ θ), θ + 2, by omega, ?_, fun p hF H => ?_⟩
  · calc 3 * (2 * 2 ^ η) * (2 * 2 ^ θ) * 2 ^ (θ + 2) = 8 * (6 * 2 ^ η * 2 ^ (2 * θ)) := by
          rw [h_step_19337, pow_add]; ring
      _ ≤ 24576 * N' := by omega
  have h_step_40185 := aux_lem_17872 (η := θ) (m := 3072 * v) (W := 3 * (2 * 2 ^ η)) (N := 3 * 2 ^ η) (τ := η) aux_sym_755
    (tags _ (by omega))
    (calc 3 * (2 * 2 ^ η) * 2 ^ (2 * θ) * u = 6 * 2 ^ η * 2 ^ (2 * θ) * u := by ring
      _ ≤ 3072 * N' * u := Nat.mul_le_mul_right u aux_sym_10069
      _ ≤ 3072 * v := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ aux_sym_6589)
    (aux_lem_1040 H le_rfl (by rw [pow_add]; omega) (by omega) le_rfl)
  have h_step_11915 := aux_lem_17872 (η := η) (m := 192 * v) (W := 3) (N := 16 * N') (τ := T) e2 (tags _ (by omega))
    (calc 3 * 2 ^ (2 * η) * u ≤ 3 * (64 * N') * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 3 e1)
      _ = 192 * (N' * u) := by ring
      _ ≤ 192 * v := Nat.mul_le_mul_left _ aux_sym_6589) h_step_40185
  refine aux_lem_4395 (aux_lem_5788 (m := v) hT hN h1 hu aux_sym_6589 hv' h_step_11915) ?_ ?_
  all_goals have aux_sym_1264 : ∀ p q : AuxNs6451, p + q = ⟨p.aux_sym_2 + q.aux_sym_2, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩ :=
    fun _ _ => rfl
  · simp only [AuxNs6451.Le, aux_sym_1264]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · simpa only [aux_sym_1264, Nat.add_zero] using hF

lemma le_of_log_lem_44 {x C n L : ℕ} (hx : 0 < x) (hT : 2 ≤ T) (n0 : 0 < n) (hn : n ≤ T) (hL : L ≤ Nat.log 2 T + 1)
    (hu : T ^ (2 * x + C + 10) ≤ u) : ∃ w, n ∣ w ∧ u ≤ x ^ L * w ∧ x ^ L * w ≤ 2 * u ∧ C * (2 * T) ^ 5 ≤ w := by
  have T1 : 1 < T := by omega
  have aux_sym_2846 : x ^ L ≤ T ^ (2 * x) :=
    calc x ^ L ≤ (2 ^ x) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le L
      _ = (2 ^ L) ^ x := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (T ^ 2) ^ x := Nat.pow_le_pow_left (by
          calc 2 ^ L ≤ 2 ^ (Nat.log 2 T + 1) := Nat.pow_le_pow_right (by norm_num) hL
            _ = 2 * 2 ^ Nat.log 2 T := by rw [pow_succ]; ring
            _ ≤ 2 * T := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
            _ ≤ T ^ 2 := by nlinarith) x
      _ = T ^ (2 * x) := by rw [← pow_mul, mul_comm]
  have h_step_27677 : 0 < x ^ L := pow_pos hx L
  have aux_sym_5441 : x ^ L * n ≤ u :=
    calc x ^ L * n ≤ T ^ (2 * x) * T ^ (C + 10) :=
          Nat.mul_le_mul aux_sym_2846 (hn.trans (Nat.le_self_pow (by omega) T))
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
  have d0 : 0 < x ^ L * n := Nat.mul_pos h_step_27677 n0
  refine ⟨(u / (x ^ L * n) + 1) * n, dvd_mul_left _ _, ?_, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := u) d0
    nlinarith
  · have := Nat.div_mul_le_self u (x ^ L * n)
    nlinarith
  · refine Nat.le_of_mul_le_mul_left ?_ h_step_27677
    have h5 : C * (2 * T) ^ 5 ≤ T ^ (C + 10) :=
      calc C * (2 * T) ^ 5 ≤ T ^ C * (T * T) ^ 5 :=
            Nat.mul_le_mul (Nat.lt_pow_self T1).le (Nat.pow_le_pow_left (by nlinarith) 5)
        _ = T ^ (C + 10) := by ring
    have := Nat.lt_div_mul_add (a := u) d0
    calc x ^ L * (C * (2 * T) ^ 5) ≤ T ^ (2 * x) * T ^ (C + 10) := Nat.mul_le_mul aux_sym_2846 h5
      _ = T ^ (2 * x + C + 10) := by rw [← pow_add]; ring_nf
      _ ≤ u := hu
      _ ≤ x ^ L * ((u / (x ^ L * n) + 1) * n) := by nlinarith

end
end aux_sym_4249.AuxNs385.AuxNs5106
