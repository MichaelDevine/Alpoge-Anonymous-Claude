import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart3

section

noncomputable section
namespace Arithmetic2
open WittSubspaceNs70

def IsCardLePred122 (blockSize : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSize k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → PolynomialRingsNs32 (ι × Fin d) (κ × Fin d) Unit n s (blockSize k) J₀ Q →
    MvpolyPolyDiscrStruct4 d ι κ n s k J₀ ((Q + 1) * blockSize k)

theorem card_le_lem_1086 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (ArtinGaloisFramesNs r) ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ 7 ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ d + 1 ≤ polynomial_rings_eq_lem_3802 d r s l m κ ∧ m + 1 ≤
        polynomial_rings_eq_lem_3802 d r s l m κ := by
  have h1 : m + 1 ≤ MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := by
    have : m + 1 ≤ MatrixLinearNs1090 m := by unfold MatrixLinearNs1090; nlinarith
    nlinarith [Nat.zero_le (SchemesCurvesNs400 d κ (d + 1)), Nat.zero_le (MatrixLinearNs1090 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (ArtinGaloisFramesNs r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = MatrixLinearNs1090 m * (l + s + 1) + SchemesCurvesNs400 d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [polynomial_rings_eq_lem_3802, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have core_arithmetic_eq_lem_23628 : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h_dvd_hyp_98 : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h_eq_hyp_32 : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem core_arithmetic_le_lem_4364 (d t : ℕ) : 2 ≤ matrixLinearDef_1332 d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold matrixLinearDef_1332
  nlinarith

theorem log_le_lem_490 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

theorem core_arithmetic_eq_zero_lem_680 (ε A : ℝ) : AbcStatement.ArtinGaloisNs1958 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end Arithmetic2
