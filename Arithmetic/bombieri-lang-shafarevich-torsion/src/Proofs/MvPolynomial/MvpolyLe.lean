module
public import Proofs.MvPolynomial.MvpolyPolySubmodule9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat TensorProduct

private lemma aux_le_lem_9569 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma aux_le_lem_996 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (aux_le_lem_9569 hG (x := x) (k := 2) (by omega))

private lemma aux_le_lem_5161 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := aux_le_lem_9569 hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma aux_le_lem_6485 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem aux_le_lem_2769 {G G' : ℕ → ℕ} (h_step_35702 : Lift G G') {g s N aux_sym_8494 rank aux_sym_4039 N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (h_step_21078 : aux_sym_8494 ∣ (G s)!) (hrank : rank ≤ G s) (aux_sym_4336 : aux_sym_4039 ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (aux_sym_4039 + 2 + (g - 1)) ≤ G' s ∧
      max (max (auxDef_13755 G s N aux_sym_8494) (max N₀ N)) ((g + rank) * (aux_sym_4039 + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, h_step_46925⟩ := h_step_35702
  have hle : ∀ x, x ≤ G x := fun x => by have := aux_le_lem_996 hG x; omega
  have aux_sym_6565 : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have h_step_21241 : G^[8] s ≤ G' s := (aux_sym_6565 (by norm_num)).trans (h_step_46925 s)
  have aux_sym_6589 : 2 * G s + 2 ≤ G^[2] s := aux_le_lem_996 hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (aux_sym_4039 + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (aux_sym_4039 + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (aux_le_lem_5161 hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := aux_sym_6565 (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have h_step_41110 : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have h_step_36730 : aux_sym_8494 ≤ (G s)! := Nat.le_of_dvd hfac h_step_21078
  have h_step_7190 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have h_step_26681 : N₀ ≤ N := Nat.le_of_dvd h_step_7190 hN₀
  have aux_sym_8343 : (G s)! ≤ G^[7] s := (aux_le_lem_6485 hG (G s)).trans (aux_sym_6565 (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (aux_le_lem_5161 hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (aux_le_lem_996 hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (aux_le_lem_6485 hG _).trans (hG.1 hc)
  have h_step_23599 : auxDef_13755 G s N aux_sym_8494 ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (aux_le_lem_5161 hG (G^[7] s)).2
    calc auxDef_13755 G s N aux_sym_8494 ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold auxDef_13755
          exact Nat.mul_le_mul (Nat.mul_le_mul (h_step_41110.trans aux_sym_8343) (h_step_36730.trans aux_sym_8343)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have h_step_41065 : (G s)! ≤ G^[8] s := aux_sym_8343.trans (aux_sym_6565 (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans h_step_21241, ?_⟩
  exact (max_le (max_le h_step_23599 (max_le (h_step_26681.trans (h_step_41110.trans h_step_41065)) (h_step_41110.trans h_step_41065))) hWs).trans h_step_21241

end aux_sym_5167.aux_sym_6953.AuxNs5683
