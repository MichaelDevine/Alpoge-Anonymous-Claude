import Proofs.WittVector.WittNumberFieldPlace23

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
  aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_4157 (ht)
open Fintype (card)

def auxDef_2746 (n g : ℕ) : ℕ := (n + 3) * g
def auxDef_974 (n g : ℕ) : ℕ := aux_sym_217 0 1 (auxDef_2746 n g) + 4 * g
def auxDef_12737 (g : ℕ) : ℕ := aux_sym_217 0 1 g * (g * g + g + 1)
def auxDef_14219 (n g : ℕ) : ℕ := auxDef_12737 g + auxDef_2746 n g
def auxDef_1509 (y : ℕ) : ℕ := 5 * y + 1
def auxDef_11623 (n y g : ℕ) : ℕ := (auxDef_974 n g + 2) ^ 20 + 4 * aux_sym_217 0 1
    (auxDef_14219 n g) + 4 + auxDef_1509 y +
  g * aux_sym_217 0 1 (auxDef_2746 n g) + 2 * auxDef_974 n g + g * g + 2 * g + 2

private theorem aux_le_lem_1941 (aux_sym_8186 : auxDef_8382) (b : ℕ) : aux_sym_217 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (aux_sym_8186 0).2.1 9 b
  rw [zero_add, zero_add, show (2 : ℕ) * 9 = 18 from rfl] at h
  change (aux_sym_6031 0)^[9 ^ 1] b ≤ _
  rw [pow_one]
  exact h

private theorem aux_le_lem_3729 {L : ℕ → ℕ} {c : ℕ} (hL : ∀ b, L b ≤ (b + 2) ^ c) (hc : 1 ≤ c)
    {n y g : ℕ}
    (hny : n ≤ y) (hyg : y ≤ g) (hg : 1 ≤ g) :
    (L ((n + 3) * g) + 4 * g + 2) ^ 20 + 4 * L (L g * (g * g + g + 1) + (n + 3) * g) + 4 +
        (5 * y + 1) +
      g * L ((n + 3) * g) + 2 * (L ((n + 3) * g) + 4 * g) + g * g + 2 * g + 2 + 2 ≤
      (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
  obtain ⟨d, hd⟩ : ∃ d, d = (c + 3) * c := ⟨_, rfl⟩
  have hdc : c ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left c (by omega)
  have mono : ∀ {i j : ℕ}, i ≤ j → (g + 2) ^ i ≤ (g + 2) ^ j :=
      fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨s, hs⟩ : ∃ s, s = (n + 3) * g := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = L g * (g * g + g + 1) := ⟨_, rfl⟩
  rw [← hs, ← hh]
  have h_step_17762 : s + 2 ≤ (g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g (show n + 3 ≤ g + 3 by omega)
    have e : (g + 2) ^ 2 = (g + 3) * g + g + 4 := by ring
    rw [hs, e]
    omega
  have h_step_54302 : L s ≤ (g + 2) ^ (2 * c) :=
    calc L s ≤ (s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ 2) ^ c := Nat.pow_le_pow_left h_step_17762 c
      _ = (g + 2) ^ (2 * c) := (pow_mul _ _ _).symm
  obtain ⟨X, hX⟩ : ∃ X, X = (g + 2) ^ (2 * c) := ⟨_, rfl⟩
  have hsq : (g + 2) ^ 2 ≤ X := by
    rw [hX]
    exact mono (by omega)
  have h_step_22956 : L s + 4 * g + 2 ≤ (g + 2) ^ (2 * c + 1) := by
    rw [pow_succ, ← hX]
    rw [← hX] at h_step_54302
    have e : X * (g + 2) = X * g + 2 * X := by ring
    have e2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    rw [e]
    omega
  have h_step_13691 : h ≤ (g + 2) ^ (c + 2) := by
    rw [pow_add, hh]
    have e : (g + 2) ^ 2 = g * g + g + 1 + (3 * g + 3) := by ring
    exact Nat.mul_le_mul (hL g) (by rw [e]; exact Nat.le_add_right _ _)
  have h_step_17317 : h + s + 2 ≤ (g + 2) ^ (c + 3) := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (c + 2) := mono (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (g + 2) ^ (c + 2) := ⟨_, rfl⟩
    rw [← hY] at h1 h_step_13691
    have e : Y * (g + 2) = Y * g + 2 * Y := by ring
    rw [pow_succ, ← hY, e]
    omega
  have h_step_34888 : L (h + s) ≤ (g + 2) ^ d :=
    calc L (h + s) ≤ (h + s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ (c + 3)) ^ c := Nat.pow_le_pow_left h_step_17317 c
      _ = (g + 2) ^ d := by rw [hd, pow_mul]
  obtain ⟨M, hM⟩ : ∃ M, M = (g + 2) ^ (d + 40 * c + 40) := ⟨_, rfl⟩
  have a1 : (L s + 4 * g + 2) ^ 20 ≤ M := by
    have h1 := Nat.pow_le_pow_left h_step_22956 20
    rw [← pow_mul] at h1
    refine h1.trans ?_
    rw [hM]
    exact mono (by omega)
  have a2 : L (h + s) ≤ M := by
    refine h_step_34888.trans ?_
    rw [hM]
    exact mono (by omega)
  have a3 : (g + 2) ^ (2 * c + 1) ≤ M := by
    rw [hM]
    exact mono (by omega)
  have aux_sym_6438 : g * L s ≤ M := by
    refine le_trans ?_ a3
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul h_step_54302 (by omega)
  have aux_sym_6135 : g * g + 7 * g + 9 ≤ 4 * M := by
    have : (g + 2) ^ 2 ≤ M := by
      rw [hM]
      exact mono (by omega)
    have e : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    omega
  have h_step_32201 : 12 ≤ (g + 2) ^ 3 := by
    have := Nat.pow_le_pow_left (show 3 ≤ g + 2 by omega) 3
    omega
  calc (L s + 4 * g + 2) ^ 20 + 4 * L (h + s) + 4 + (5 * y + 1) + g * L s + 2 *
        (L s + 4 * g) + g * g + 2 * g + 2
        + 2 ≤ 12 * M := by omega
    _ ≤ (g + 2) ^ 3 * M := Nat.mul_le_mul_right M h_step_32201
    _ = (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
      rw [hM, ← pow_add, ← hd]
      congr 1
      omega

private theorem aux_lem_33159 {c : ℕ} (hc : c ≤ 10 ^ 19) {y : ℕ} (hy : 1 ≤ y) :
    (c + 3) * c + 40 * c + 43 + 1 ≤ (y + 2) ^ 100 :=
  calc (c + 3) * c + 40 * c + 43 + 1 ≤ (10 ^ 19 + 3) * 10 ^ 19 + 40 * 10 ^ 19 + 44 := by
        have := Nat.mul_le_mul (show c + 3 ≤ 10 ^ 19 + 3 by omega) hc
        omega
    _ ≤ 3 ^ 100 := by norm_num
    _ ≤ (y + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100

private theorem aux_le_lem_7793 {S G E B T : ℕ} (hS : S ≤ G ^ E) (hG : 3 ≤ G) (hB : 1 ≤ B)
    (hT : (E + 1) * B ≤ T) : 3 * S ^ B ≤ G ^ T :=
  calc 3 * S ^ B ≤ G * (G ^ E) ^ B := Nat.mul_le_mul hG (Nat.pow_le_pow_left hS B)
    _ = G ^ (E * B + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ G ^ T := Nat.pow_le_pow_right (by omega) (by rw [add_mul, one_mul] at hT; omega)

theorem aux_le_lem_2144 (aux_sym_8186 : auxDef_8382) {n y g : ℕ} (hn : 0 < n) (hny : n ≤ y) (hyg : y ≤ g) :
    (auxDef_1509 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ 10 ^ 20 ∧
      3 * ((auxDef_11623 n y g : ℝ) + 2) ^ ((auxDef_1509 y + 2) ^ (2 * 10 ^ 19)) ≤
          ((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20) := by
  have hy : 1 ≤ y := by omega
  have hpos : 0 < y + 2 := by omega
  have hB : (auxDef_1509 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ (6 * 10 ^ 19) :=
    calc (auxDef_1509 y + 2) ^ (2 * 10 ^ 19) ≤ ((y + 2) ^ 3) ^ (2 * 10 ^ 19) :=
          Nat.pow_le_pow_left (by
            have h3 := Nat.mul_le_mul (show 3 ≤ y + 2 by omega) (show 3 ≤ y + 2 by omega)
            rw [pow_succ, pow_two]
            unfold auxDef_1509
            nlinarith) _
      _ = (y + 2) ^ (6 * 10 ^ 19) := by rw [← pow_mul, show 3 * (2 * 10 ^ 19) =
                                          6 * 10 ^ 19 by norm_num]
  refine ⟨hB.trans (Nat.pow_le_pow_right hpos (by norm_num)), ?_⟩
  have hS : auxDef_11623 n y g + 2 ≤ _ :=
    aux_le_lem_3729 (aux_le_lem_1941 aux_sym_8186) (Nat.one_le_pow _ _ (by norm_num)) hny hyg (by omega)
  have hE := aux_lem_33159 (c := 11 ^ 18) (by norm_num) hy
  have hB1 : 1 ≤ (auxDef_1509 y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  generalize (auxDef_1509 y + 2) ^ (2 * 10 ^ 19) = B at hB hB1 ⊢
  have hT : ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤ (y + 2) ^ 10 ^ 20 :=
    calc ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤
          (y + 2) ^ 100 * (y + 2) ^ (6 * 10 ^ 19) :=
          Nat.mul_le_mul hE hB
      _ = (y + 2) ^ (100 + 6 * 10 ^ 19) := (pow_add _ _ _).symm
      _ ≤ (y + 2) ^ 10 ^ 20 := Nat.pow_le_pow_right hpos (by norm_num)
  generalize (y + 2) ^ 10 ^ 20 = T at hT ⊢
  have h := aux_le_lem_7793 hS (by omega : 3 ≤ g + 2) hB1 hT
  exact_mod_cast h

end aux_sym_5167.AuxNs1036
