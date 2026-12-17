import Proofs.NumberField.NumberFieldMvpolySubfield
import Proofs.General.AuxLeLemmas76

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 NumberField MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs890 aux_sym_5167.aux_sym_6159
open AuxNs535

namespace AuxNs1088

variable {g x : ℕ}

theorem log_le_lem_832 (S : ℕ) : Nat.log 2 ((aux_sym_7170 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((aux_sym_7170 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [aux_sym_7170, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem aux_eq_lem_4419 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = aux_sym_8097 4 x := by
  rw [depth, hX]
  rfl

theorem aux_le_lem_6633 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ aux_sym_4185 (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [aux_sym_4185, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem aux_le_lem_7085 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : aux_sym_6365 g ≤ aux_sym_8097 4 (x + 1) := by
  have hc := (aux_le_lem_6633 hX).2.2.1
  rw [aux_sym_6365, depth, hX]
  have hs : aux_sym_8097 2 x + aux_sym_4185 (g + 1) 2 ≤ aux_sym_8097 2 (x + 1) :=
    aux_le_lem_5650 (h := 1) le_rfl (aux_le_lem_8338 hc) le_rfl le_rfl
  exact (aux_le_lem_1455 2 hs).trans_eq (aux_eq_lem_6912 2 (x + 1) 2)

theorem aux_le_lem_100 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : aux_decl_297 g ≤ aux_sym_8097 5 (x + 2) := by
  rw [aux_decl_297]
  exact aux_le_lem_7991 (aux_le_lem_7339 (aux_le_lem_7085 hX) le_rfl)

theorem aux_le_lem_7015 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (aux_decl_297 g + aux_sym_4185 (aux_decl_297 g) 4) ≤ aux_sym_8097 7 (x + 7) := by
  have hc := aux_le_lem_100 hX
  have h_step_8262 := (aux_le_lem_6633 hX).1
  generalize aux_decl_297 g = C at hc ⊢
  rw [aux_sym_4185]
  have aux_sym_9197 : C + 1 ≤ aux_sym_8097 5 (x + 3) := aux_le_lem_7339 hc (by omega)
  have h_step_47979 : 1000 ≤ aux_sym_8097 5 x := aux_le_lem_8338 (le_trans (by norm_num) h_step_8262)
  have hm : 1000 * (C + 1) ≤ aux_sym_8097 5 (x + 4) := aux_le_lem_4157 h_step_47979 aux_sym_9197 (by omega) (by omega)
  have aux_sym_3668 : 1000 * (C + 1) * (1000 * (C + 1)) ≤ aux_sym_8097 5 (x + 5) := aux_le_lem_4157 hm hm (by omega) (by omega)
  have h_step_12318 : (1000 * (C + 1)) ^ 4 ≤ aux_sym_8097 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ aux_sym_8097 5 (x + 6) := aux_le_lem_4157 aux_sym_3668 aux_sym_3668 (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ aux_sym_8097 5 (x + 7) := aux_le_lem_5650 hc h_step_12318 (by omega) (by omega)
  exact (aux_le_lem_1455 2 hsum).trans_eq (aux_eq_lem_6912 5 (x + 7) 2)

theorem aux_le_lem_7735 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (aux_decl_297 g + 1) + Nat.log 2 (auxDef_5695 g : ℕ) + 3) ≤ aux_sym_8097 8 (x + 12) := by
  have h_step_8262 := (aux_le_lem_6633 hX).1
  have hc1 : aux_decl_297 g + 1 ≤ aux_sym_8097 5 (x + 3) := aux_le_lem_7339 (aux_le_lem_100 hX) (by omega)
  have h1 : size (aux_decl_297 g + 1) ≤ aux_sym_8097 8 (x + 9) :=
    aux_le_lem_7227 ((aux_le_lem_1455 2 hc1).trans_eq (aux_eq_lem_6912 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (auxDef_5695 g : ℕ) ≤ aux_sym_8097 8 (x + 9) := by
    rw [auxDef_5695]
    refine (log_le_lem_832 _).trans ?_
    have hS := aux_le_lem_7015 hX
    generalize size (aux_decl_297 g + aux_sym_4185 (aux_decl_297 g) 4) = S at hS ⊢
    have aux_sym_5782 : S ≤ aux_sym_8097 8 (x + 7) := aux_le_lem_7227 hS (by norm_num) le_rfl
    have h_step_6083 : 2 ^ S ≤ aux_sym_8097 8 (x + 7) := aux_le_lem_7991 hS
    have hS2 : S * 2 ^ S ≤ aux_sym_8097 8 (x + 8) := aux_le_lem_4157 aux_sym_5782 h_step_6083 (by omega) (by omega)
    exact aux_le_lem_4157 hS2 aux_sym_5782 (by omega) (by omega)
  have h3 : 3 ≤ aux_sym_8097 8 x := aux_le_lem_8338 (le_trans (by norm_num) h_step_8262)
  have h12 : size (aux_decl_297 g + 1) + Nat.log 2 (auxDef_5695 g : ℕ) ≤ aux_sym_8097 8 (x + 10) :=
    aux_le_lem_5650 h1 h2 (by omega) (by omega)
  have hsum : size (aux_decl_297 g + 1) + Nat.log 2 (auxDef_5695 g : ℕ) + 3 ≤ aux_sym_8097 8 (x + 11) :=
    aux_le_lem_5650 h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ aux_sym_8097 8 (x + 11) := by
    rw [aux_eq_lem_4419 hX]
    exact aux_le_lem_7227 le_rfl (by norm_num) (by omega)
  exact aux_le_lem_4157 hd hsum (by omega) (by omega)

theorem aux_le_lem_3683 (hF : AuxNs391.auxDef_8382) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : aux_sym_6064 g ≤ aux_sym_8097 8 (x + 13) := by
  obtain ⟨h_step_8262, hg, -, hE⟩ := aux_le_lem_6633 hX
  have hβ := aux_le_lem_7085 hX
  have hG := (hF 0).2.1 9 (2 ^ aux_sym_6365 g)
  rw [aux_sym_6064, auxDef_5015]
  generalize aux_sym_6365 g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have aux_sym_4104 : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have h_step_6493 : β + 1 + 1 ≤ aux_sym_8097 4 (x + 3) := aux_le_lem_7339 (aux_le_lem_7339 hβ le_rfl) le_rfl
  have aux_sym_4384 : E ≤ aux_sym_8097 4 x := aux_le_lem_8338 hE
  have aux_sym_5406 : (0 + 2 ^ β + 2) ^ E ≤ aux_sym_8097 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left aux_sym_4104 E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ aux_sym_8097 5 (x + 4) := aux_le_lem_7991 (aux_le_lem_4157 h_step_6493 aux_sym_4384 (by omega) (by omega))
  have h_step_16681 := hG.trans aux_sym_5406
  generalize (AuxNs391.aux_sym_6031 0)^[9] (2 ^ β) = F at h_step_16681 ⊢
  have hB : 2 ^ β ≤ aux_sym_8097 5 (x + 1) := aux_le_lem_7991 hβ
  have h1 : 2 ^ β * F ≤ aux_sym_8097 5 (x + 5) := aux_le_lem_4157 hB h_step_16681 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ aux_sym_8097 5 (x + 6) :=
    aux_le_lem_5650 (aux_le_lem_8338 (le_trans (by norm_num) h_step_8262)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ aux_sym_8097 5 (x + 7) := aux_le_lem_4157 hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ aux_sym_8097 5 (x + 8) :=
    aux_le_lem_5650 (aux_le_lem_8338 (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ aux_sym_8097 5 (x + 9) := aux_le_lem_7339 h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ aux_sym_8097 5 (x + 10) := aux_le_lem_4157 h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ aux_sym_8097 5 (x + 11) := aux_le_lem_4157 hq hq (by omega) (by omega)
  have h_step_3077 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ aux_sym_8097 5 (x + 12) :=
    aux_le_lem_4157 hq4 h5 (by omega) (by omega)
  have aux_sym_10106 : 10 ^ 15 * (p + 1) ^ 5 ≤ aux_sym_8097 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ aux_sym_8097 5 (x + 13) := aux_le_lem_4157 (aux_le_lem_8338 h_step_8262) h_step_3077 (by omega) (by omega)
  exact (aux_le_lem_1455 3 aux_sym_10106).trans_eq (aux_eq_lem_6912 5 (x + 13) 3)

end AuxNs1088

open AuxNs1088 in
theorem aux_lem_31216 : AuxNs5494.AuxNs1088 := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ aux_sym_8097 8 (x + 12) := aux_le_lem_7735 hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_step_24143 : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [auxDef_7394]
    exact (aux_le_lem_4157 hc (aux_le_lem_3683 hF hX) (by omega) (by omega)).trans (aux_le_lem_1455 8 h_step_24143)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h_step_32521 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [auxDef_2572, auxDef_7394]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ aux_sym_8097 2 (m + 1) := aux_le_lem_4157 (aux_le_lem_8338 hn) (aux_le_lem_8338 hn) (by omega) (by omega)
    have h2 : n * n * n ≤ aux_sym_8097 2 (m + 2) := aux_le_lem_4157 h1 (aux_le_lem_8338 hn) (by omega) (by omega)
    have h_step_32201 : 10 ^ 4 * n ^ 3 ≤ aux_sym_8097 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ aux_sym_8097 2 (m + 3) := aux_le_lem_4157 (aux_le_lem_8338       h4) h2 (by omega) (by omega)
    have aux_sym_5406 : 2 ^ (10 ^ 4 * n ^ 3) ≤ aux_sym_8097 4 (m + 3) :=
      aux_le_lem_7227 (aux_le_lem_7991 h_step_32201) (by norm_num) le_rfl
    have aux_sym_5417 : aux_sym_6365 g + 1 ≤ aux_sym_8097 4 (m + 3) := aux_le_lem_7339 (aux_le_lem_7085 hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (aux_sym_6365 g + 1) ≤ aux_sym_8097 4 (m + 4) :=
      aux_le_lem_4157 aux_sym_5406 aux_sym_5417 (by omega) (by omega)
    have h_step_43446 : aux_sym_8097 4 (2 ^ (10 ^ 4 * n ^ 3) * (aux_sym_6365 g + 1)) ≤ aux_sym_8097 8 (m + 12) :=
      aux_le_lem_7227 ((aux_le_lem_1455 4 hA).trans_eq (aux_eq_lem_6912 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ aux_sym_8097 8 (m + 12) := aux_le_lem_7227 hc le_rfl (by omega)
    exact (aux_le_lem_4157 hc' h_step_43446 (by omega) (by omega)).trans (aux_le_lem_1455 8 h_step_32521)
  · rw [aux_eq_lem_4419 hX]
    exact aux_le_lem_8338 (aux_le_lem_6633 hX).2.1
  · rw [auxDef_7394, auxDef_6666]
    refine aux_le_lem_1455 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end aux_sym_5167.AuxNs5494
