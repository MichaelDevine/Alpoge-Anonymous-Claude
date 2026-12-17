import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.MvPolynomial.MvpolySubmoduleLe2

set_option autoImplicit false
namespace aux_sym_9716.P.AuxNs1720
open aux_sym_3620

theorem aux_eq_lem_12194 (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem aux_lem_25515 : aux_sym_6058 (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold aux_sym_6058; rw [e2]; omega

theorem aux_sym_110 {n a : ℕ} (hn : aux_sym_6058 n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold aux_sym_6058 at hn; omega
  exact (h hn).trans ((aux_le_lem_1476 99 n).trans (ack_le_ack (by norm_num) h2))

theorem aux_sym_277 {z a : ℕ} (hz : aux_sym_6058 z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((aux_le_lem_1476 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem aux_le_lem_2870 {a b c R X Y : ℕ} (hR : aux_sym_6058 R) (hac : a < c) (hbc : b < c) (hX : X ≤ aux_sym_9569 b R Y) :
    aux_sym_9569 a R X ≤ aux_sym_9569 c R Y := by
  unfold aux_sym_9569 at *
  have hA : E a R ≤ E (max a b) R := aux_le_lem_9176 (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := aux_le_lem_9176 (le_max_right a b) R
  have hM : aux_sym_6058 (E (max a b) R) := hR.E _
  have h4 : aux_sym_8248 (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← aux_eq_lem_13095]; exact aux_le_lem_9176 (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have aux_sym_5944 : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := aux_sym_5944.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) aux_sym_5944]
  have h3 : (M + 1) * M ≤ aux_sym_8248 M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.aux_decl_256 le_rfl) Le.aux_sym_373) (Le.aux_decl_256 le_rfl)
    exact (this hM).trans (aux_le_lem_2757 (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem aux_sym_3108 (a R X : ℕ) (hR : aux_sym_6058 R) : X ≤ aux_sym_9569 a R X ∧ aux_sym_9569 a (E 1 R) X = aux_sym_9569 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ aux_sym_9569 1 R X ∧ X ^ n ≤ aux_sym_9569 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ aux_sym_9569 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold aux_sym_9569; rw [aux_eq_lem_9873], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold aux_sym_9569
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (aux_le_lem_6896 a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold aux_sym_9569
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := aux_sym_10407 hR (by
      repeat' first | exact Le.aux_decl_256 hn | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold aux_sym_9569
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (aux_le_lem_6896 1 R)))
  · unfold aux_sym_9569
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := aux_sym_302 (k := 1) hR (by
      repeat' first | exact Le.aux_decl_256 le_rfl | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem aux_lem_11427 (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : aux_sym_6058 (ack 5 (H + 99)) := aux_lem_25515.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine aux_sym_277 hz ?_
    unfold aux_sym_9078.N.aux_sym_27
    repeat' first | exact Le.aux_decl_256 h1 | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact aux_sym_277 hz (Le.mul Le.aux_sym_373 (Le.aux_decl_256 (hh h' hh')))

theorem aux_le_lem_698 (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : aux_sym_6058 (ack 6 g) := aux_lem_25515.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← aux_eq_lem_12194, ← aux_eq_lem_12194]
    refine aux_sym_110 hG ?_
    repeat' first | exact Le.aux_decl_256 hg | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (aux_eq_lem_12194 _).le
  have hz : aux_sym_6058 (ack 5 (32 * (g + 1) ^ 2 + 99)) := aux_lem_25515.mono (ack_mono_right 5 (by omega))
  have aux_sym_7098 : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← aux_eq_lem_12194, ← aux_eq_lem_12194]
    exact aux_sym_110 (hz.mono s2) (Le.add (Le.aux_lem_357 (Le.aux_decl_256 s2)) Le.aux_sym_373)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := aux_le_lem_7764 le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := aux_eq_lem_12194 _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem aux_lem_29062 (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → aux_sym_9569 99 R d ≤ bound g d := by
  refine ⟨_, aux_lem_11427 _, fun d hd => ?_⟩
  unfold aux_sym_9569 bound
  have hA : aux_sym_6058 (ack 6 (g + 9)) := aux_lem_25515.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have aux_sym_5488 : d + 2 ≤ ack 6 (g + 9) * d := by unfold aux_sym_6058 at hA; nlinarith
  exact (Nat.pow_le_pow_left aux_sym_5488 _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (aux_le_lem_698 g))

end aux_sym_9716.P.AuxNs1720

theorem aux_sym_9716.P.aux_sym_373 : aux_sym_9716.AuxNs1720 :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => aux_sym_9716.P.AuxNs1720.aux_le_lem_2870 hR hac hbc hX,
    fun a R X hR => aux_sym_9716.P.AuxNs1720.aux_sym_3108 a R X hR, aux_sym_9716.P.AuxNs1720.aux_lem_29062⟩
