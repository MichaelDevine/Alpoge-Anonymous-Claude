import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
  Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open AbcStatement (ht)
open Fintype (card)

def polynomialRingsDef_256 (n g : ℕ) : ℕ := (n + 3) * g
def polynomialRingsDef_104 (n g : ℕ) : ℕ := artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) + 4 * g
def polynomialRingsDef_1136 (g : ℕ) : ℕ := artinGaloisDef_40 0 1 g * (g * g + g + 1)
def polynomialRingsDef_1246 (n g : ℕ) : ℕ := polynomialRingsDef_1136 g + polynomialRingsDef_256 n g
def polynomialRingsDef_140 (y : ℕ) : ℕ := 5 * y + 1
def IsPolynomialRingsLePred172 (n y g : ℕ) : ℕ := (polynomialRingsDef_104 n g + 2) ^ 20 + 4 * artinGaloisDef_40 0 1
    (polynomialRingsDef_1246 n g) + 4 + polynomialRingsDef_140 y +
  g * artinGaloisDef_40 0 1 (polynomialRingsDef_256 n g) + 2 * polynomialRingsDef_104 n g + g * g + 2 * g + 2

private theorem polynomial_rings_le_lem_356 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (b : ℕ) : artinGaloisDef_40 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (witt_subspace_eq_of_mvpoly_poly_lem_350 0).2.1 9 b
  rw [zero_add, zero_add, show (2 : ℕ) * 9 = 18 from rfl] at h
  change (coreArithmeticDef_1626 0)^[9 ^ 1] b ≤ _
  rw [pow_one]
  exact h

private theorem polynomial_rings_le_lem_688 {L : ℕ → ℕ} {c : ℕ} (hL : ∀ b, L b ≤ (b + 2) ^ c) (hc : 1 ≤ c)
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
  have h_step_hyp_20072 : s + 2 ≤ (g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g (show n + 3 ≤ g + 3 by omega)
    have e : (g + 2) ^ 2 = (g + 3) * g + g + 4 := by ring
    rw [hs, e]
    omega
  have h_le_hyp_14948 : L s ≤ (g + 2) ^ (2 * c) :=
    calc L s ≤ (s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ 2) ^ c := Nat.pow_le_pow_left h_step_hyp_20072 c
      _ = (g + 2) ^ (2 * c) := (pow_mul _ _ _).symm
  obtain ⟨X, hX⟩ : ∃ X, X = (g + 2) ^ (2 * c) := ⟨_, rfl⟩
  have hsq : (g + 2) ^ 2 ≤ X := by
    rw [hX]
    exact mono (by omega)
  have h_le_hyp_6388 : L s + 4 * g + 2 ≤ (g + 2) ^ (2 * c + 1) := by
    rw [pow_succ, ← hX]
    rw [← hX] at h_le_hyp_14948
    have e : X * (g + 2) = X * g + 2 * X := by ring
    have e2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    rw [e]
    omega
  have h_le_hyp_3772 : h ≤ (g + 2) ^ (c + 2) := by
    rw [pow_add, hh]
    have e : (g + 2) ^ 2 = g * g + g + 1 + (3 * g + 3) := by ring
    exact Nat.mul_le_mul (hL g) (by rw [e]; exact Nat.le_add_right _ _)
  have h_le_hyp_4790 : h + s + 2 ≤ (g + 2) ^ (c + 3) := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (c + 2) := mono (by omega)
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (g + 2) ^ (c + 2) := ⟨_, rfl⟩
    rw [← hY] at h1 h_le_hyp_3772
    have e : Y * (g + 2) = Y * g + 2 * Y := by ring
    rw [pow_succ, ← hY, e]
    omega
  have h_step_hyp_39488 : L (h + s) ≤ (g + 2) ^ d :=
    calc L (h + s) ≤ (h + s + 2) ^ c := hL _
      _ ≤ ((g + 2) ^ (c + 3)) ^ c := Nat.pow_le_pow_left h_le_hyp_4790 c
      _ = (g + 2) ^ d := by rw [hd, pow_mul]
  obtain ⟨M, hM⟩ : ∃ M, M = (g + 2) ^ (d + 40 * c + 40) := ⟨_, rfl⟩
  have a1 : (L s + 4 * g + 2) ^ 20 ≤ M := by
    have h1 := Nat.pow_le_pow_left h_le_hyp_6388 20
    rw [← pow_mul] at h1
    refine h1.trans ?_
    rw [hM]
    exact mono (by omega)
  have a2 : L (h + s) ≤ M := by
    refine h_step_hyp_39488.trans ?_
    rw [hM]
    exact mono (by omega)
  have a3 : (g + 2) ^ (2 * c + 1) ≤ M := by
    rw [hM]
    exact mono (by omega)
  have polynomial_rings_le_lem_1128 : g * L s ≤ M := by
    refine le_trans ?_ a3
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul h_le_hyp_14948 (by omega)
  have polynomial_rings_le_lem_1056 : g * g + 7 * g + 9 ≤ 4 * M := by
    have : (g + 2) ^ 2 ≤ M := by
      rw [hM]
      exact mono (by omega)
    have e : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    omega
  have h_step_hyp_36490 : 12 ≤ (g + 2) ^ 3 := by
    have := Nat.pow_le_pow_left (show 3 ≤ g + 2 by omega) 3
    omega
  calc (L s + 4 * g + 2) ^ 20 + 4 * L (h + s) + 4 + (5 * y + 1) + g * L s + 2 *
        (L s + 4 * g) + g * g + 2 * g + 2
        + 2 ≤ 12 * M := by omega
    _ ≤ (g + 2) ^ 3 * M := Nat.mul_le_mul_right M h_step_hyp_36490
    _ = (g + 2) ^ ((c + 3) * c + 40 * c + 43) := by
      rw [hM, ← pow_add, ← hd]
      congr 1
      omega

private theorem core_arithmetic_le_lem_6780 {c : ℕ} (hc : c ≤ 10 ^ 19) {y : ℕ} (hy : 1 ≤ y) :
    (c + 3) * c + 40 * c + 43 + 1 ≤ (y + 2) ^ 100 :=
  calc (c + 3) * c + 40 * c + 43 + 1 ≤ (10 ^ 19 + 3) * 10 ^ 19 + 40 * 10 ^ 19 + 44 := by
        have := Nat.mul_le_mul (show c + 3 ≤ 10 ^ 19 + 3 by omega) hc
        omega
    _ ≤ 3 ^ 100 := by norm_num
    _ ≤ (y + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100

private theorem polynomial_rings_le_lem_1412 {S G E B T : ℕ} (hS : S ≤ G ^ E) (hG : 3 ≤ G) (hB : 1 ≤ B)
    (hT : (E + 1) * B ≤ T) : 3 * S ^ B ≤ G ^ T :=
  calc 3 * S ^ B ≤ G * (G ^ E) ^ B := Nat.mul_le_mul hG (Nat.pow_le_pow_left hS B)
    _ = G ^ (E * B + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    _ ≤ G ^ T := Nat.pow_le_pow_right (by omega) (by rw [add_mul, one_mul] at hT; omega)

theorem polynomial_rings_le_lem_396 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) {n y g : ℕ} (hn : 0 < n) (hny : n ≤ y) (hyg : y ≤ g) :
    (polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ 10 ^ 20 ∧
      3 * ((IsPolynomialRingsLePred172 n y g : ℝ) + 2) ^ ((polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19)) ≤
          ((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20) := by
  have hy : 1 ≤ y := by omega
  have hpos : 0 < y + 2 := by omega
  have hB : (polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19) ≤ (y + 2) ^ (6 * 10 ^ 19) :=
    calc (polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19) ≤ ((y + 2) ^ 3) ^ (2 * 10 ^ 19) :=
          Nat.pow_le_pow_left (by
            have h3 := Nat.mul_le_mul (show 3 ≤ y + 2 by omega) (show 3 ≤ y + 2 by omega)
            rw [pow_succ, pow_two]
            unfold polynomialRingsDef_140
            nlinarith) _
      _ = (y + 2) ^ (6 * 10 ^ 19) := by rw [← pow_mul, show 3 * (2 * 10 ^ 19) =
                                          6 * 10 ^ 19 by norm_num]
  refine ⟨hB.trans (Nat.pow_le_pow_right hpos (by norm_num)), ?_⟩
  have hS : IsPolynomialRingsLePred172 n y g + 2 ≤ _ :=
    polynomial_rings_le_lem_688 (polynomial_rings_le_lem_356 witt_subspace_eq_of_mvpoly_poly_lem_350) (Nat.one_le_pow _ _ (by norm_num)) hny hyg (by omega)
  have hE := core_arithmetic_le_lem_6780 (c := 11 ^ 18) (by norm_num) hy
  have hB1 : 1 ≤ (polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  generalize (polynomialRingsDef_140 y + 2) ^ (2 * 10 ^ 19) = B at hB hB1 ⊢
  have hT : ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤ (y + 2) ^ 10 ^ 20 :=
    calc ((11 ^ 18 + 3) * 11 ^ 18 + 40 * 11 ^ 18 + 43 + 1) * B ≤
          (y + 2) ^ 100 * (y + 2) ^ (6 * 10 ^ 19) :=
          Nat.mul_le_mul hE hB
      _ = (y + 2) ^ (100 + 6 * 10 ^ 19) := (pow_add _ _ _).symm
      _ ≤ (y + 2) ^ 10 ^ 20 := Nat.pow_le_pow_right hpos (by norm_num)
  generalize (y + 2) ^ 10 ^ 20 = T at hT ⊢
  have h := polynomial_rings_le_lem_1412 hS (by omega : 3 ≤ g + 2) hB1 hT
  exact_mod_cast h

end Arithmetic2.FixedDegree
