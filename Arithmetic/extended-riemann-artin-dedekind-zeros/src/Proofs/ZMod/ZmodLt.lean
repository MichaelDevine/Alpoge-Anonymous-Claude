module

public import Proofs.ZMod.ZmodDefs2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs362

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544

variable (S : AuxNs6424)

theorem aux_lem_3482 : 0 < S.P := by
  have := S.fld_1652
  omega

theorem aux_eq_lem_5057 (j : ℕ) : S.N j = S.P * S.aux_sym_11007 j := by
  obtain ⟨r', hr⟩ : ∃ r', S.r = r' + 1 := ⟨S.r - 1, by have := S.fld_2639; omega⟩
  simp only [AuxNs6424.N, AuxNs6424.aux_sym_11007, AuxNs6424.Ω, hr, Nat.add_sub_cancel]
  ring

theorem aux_sym_8414 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) := by
  have h : S.r - j = (S.r - (j + 1)) + 1 := by omega
  simp only [AuxNs6424.N, h]
  ring

theorem aux_sym_4848 : S.N 0 = S.Ω * S.aux_sym_2654 := by
  simp [AuxNs6424.N, AuxNs6424.aux_sym_2654]

theorem aux_eq_lem_2650 (j : ℕ) (a T : ℤ) : aux_sym_102 S.P j a T % S.P = T % S.P := by
  unfold aux_sym_102
  split_ifs
  · have h := (Int.mod_modEq (T + a % S.P) S.P).sub_right (a % S.P)
    simp only [add_sub_cancel_right] at h
    exact h
  · have h := (Int.mod_modEq (a % S.P - T) S.P).sub_left (a % S.P)
    simp only [sub_sub_cancel] at h
    exact h

theorem aux_eq_lem_10615 {P q r : ℤ} (hP : 0 < P) (h0 : 0 ≤ r) (h1 : r < P) : (P * q + r) / P = q := by
  rw [add_comm, Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]

theorem aux_eq_lem_4868 (j : ℕ) (a T : ℤ) : (a + aux_sym_6061 j * aux_sym_102 S.P j a T) / S.P = a / S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast aux_lem_3482 S
  have ha := Int.emod_def a S.P
  unfold aux_sym_102 aux_sym_6061
  split_ifs with hj
  · rw [hj.neg_one_pow, one_mul]
    have e : a + ((T + a % S.P) % S.P - a % S.P) = S.P * (a / S.P) + (T + a % S.P) % S.P := by
      linarith
    rw [e, aux_eq_lem_10615 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]
  · rw [(Nat.not_even_iff_odd.1 hj).neg_one_pow]
    have e : a + -1 * (a % S.P - (a % S.P - T) % S.P) = S.P * (a / S.P) + (a % S.P - T) % S.P := by
      linarith
    rw [e, aux_eq_lem_10615 hP (Int.emod_nonneg _ hP.ne') (Int.emod_lt_of_pos _ hP)]

theorem aux_lt_lem_1113 (j : ℕ) (a T : ℤ) : |aux_sym_102 S.P j a T| < S.P := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast aux_lem_3482 S
  unfold aux_sym_102
  rw [abs_lt]
  split_ifs
  · have h1 := Int.emod_nonneg (T + a % S.P) hP.ne'
    have h2 := Int.emod_lt_of_pos (T + a % S.P) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith
  · have h1 := Int.emod_nonneg (a % S.P - T) hP.ne'
    have h2 := Int.emod_lt_of_pos (a % S.P - T) hP
    have h3 := Int.emod_nonneg a hP.ne'
    have h4 := Int.emod_lt_of_pos a hP
    constructor <;> linarith

variable {S} {D : Type} [Fintype D] [DecidableEq D] (L : AuxNs4832 S D)

theorem aux_le_lem_9218 (j : ℕ) (ω : aux_sym_1797) (c : D) : |L.T j ω c| ≤ S.Ω := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast aux_lem_3482 S
  have h_step_54887 : (1 : ℤ) ≤ S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne S.Ω)
  induction j with
  | zero =>
    simp only [AuxNs4832.T]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (L.aux_sym_1535 ω c)).le
  | succ j ih =>
    simp only [AuxNs4832.T]
    set t := aux_sym_102 S.P j (L.aux_sym_7132 j ω c) (L.T j ω c)
    have hd : (S.P : ℤ) ∣ L.T j ω c - t := by
      refine Int.dvd_of_emod_eq_zero ?_
      rw [Int.sub_emod, aux_eq_lem_2650, sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.mul_ediv_cancel_left _ hP.ne']
    have ht : |t| < S.P := aux_lt_lem_1113 S j (L.aux_sym_7132 j ω c) (L.T j ω c)
    have h1 : |(S.P : ℤ) * q| ≤ S.Ω + S.P - 1 := by
      rw [← hq]
      have := abs_sub (L.T j ω c) t
      omega
    rw [abs_mul, abs_of_pos hP] at h1
    nlinarith [abs_nonneg q]

theorem aux_eq_lem_15275 (j : ℕ) (ω : aux_sym_1797) : zmodDef_91 S.P (L.X' j ω) = L.δ j ω := by
  have hdvd : S.P ∣ S.N j := ⟨S.aux_sym_11007 j, aux_eq_lem_5057 S j⟩
  funext c
  simp only [zmodDef_91, AuxNs4832.X', AuxNs4832.δ, AuxNs4832.X]
  rw [← ZMod.cast_eq_val, ZMod.cast_add hdvd, ZMod.cast_mul hdvd, ZMod.cast_natCast hdvd,
    ZMod.cast_intCast hdvd, ZMod.natCast_self, zero_mul, add_zero]

theorem aux_lem_31658 : auxDef_10189 (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hV, hA⟩ := h
  funext j c
  simp only [AuxNs4832.H, AuxNs4832.aux_sym_7132, hV, hA]

end aux_sym_10207.aux_sym_141.AuxNs5544.AuxNs362
