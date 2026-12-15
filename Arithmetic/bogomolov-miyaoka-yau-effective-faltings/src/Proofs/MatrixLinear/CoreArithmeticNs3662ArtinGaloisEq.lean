import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

theorem Place.artin_galois_eq_zero_lem_4 (P : Place k F) : P.nat_deg_exists_lem 0 = 0 := by
  unfold Place.nat_deg_exists_lem
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold Place.IsIdealAbsExistsPred6
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.matrix_linear_ne_zero_lem_434 (hC : ArtinGaloisStruct412) (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (Φ : Frame k F)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.artin_galois_eq_zero_lem_4] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨CombinatoricsGraphNs140, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F CombinatoricsGraphNs140 Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.matrix_linear_ne_zero_lem_864 (hC : ArtinGaloisStruct412) (hE : IsLinearRecurrenceLtPred6) (hO : ArtinGaloisStruct190) (hK : ArtinGaloisStruct500) (Φ : Frame k F)
    (P : Place k F) {z : F} (hz : P.nat_deg_exists_lem z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.nat_deg_exists_lem (Φ.D z)) :=
  ⟨Φ.matrix_linear_ne_zero_lem_434 hC hE hO P hz, hK k F Φ P z hz⟩

end Arithmetic2.CoreArithmeticNs3662
