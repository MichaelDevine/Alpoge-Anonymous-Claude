module
public import Proofs.ArtinGalois.Subspace2WittMatrix30

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

theorem core_arithmetic_le_lem_6602 (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (h_le_hyp_3076 : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have core_arithmetic_eq_lem_23628 : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have h_dvd_hyp_98 : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ core_arithmetic_eq_lem_23628
      _ = S ^ 8 := by ring
  omega

theorem core_arithmetic_lt_lem_740 : IsArtinGaloisLePred86 := by
  intro N q d t u _ _
  simp only [artinGaloisDef_326, kappa22]
  refine core_arithmetic_le_lem_6602 _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end Arithmetic2.Roth.Subspace2
