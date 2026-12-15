module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open scoped Pointwise

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ideal_card_lt_lem {p : ℕ} (h : 0 < idealDiscrPrimeDef L 1 p) : idealDiscrPrimeDef L 1 p = 1 := by
  classical
  unfold idealDiscrPrimeDef at h ⊢
  split_ifs at h ⊢ with hp
  · have hN : 0 < Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} := by
      by_contra hN
      have h0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
          IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by omega
      rw [h0] at h
      simp at h
    obtain ⟨⟨P₀, hP₀, hF₀⟩⟩ := (Nat.card_pos_iff.mp hN).1
    have core_arithmetic_eq_lem_7230 : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
      intro P hP
      have : P₀.IsPrime := hP₀.1
      have : P₀.LiesOver (Ideal.span {(p : ℤ)}) := hP₀.2
      have : P.IsPrime := hP.1
      have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
      obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P₀ P
        (L ≃ₐ[ℚ] L)
      have key := hF₀.conj σ
      rw [mul_one, mul_inv_cancel, hσ] at key
      exact key
    have heq : Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} =
        Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun hP => hP.1, fun hP => ⟨hP, core_arithmetic_eq_lem_7230 P hP⟩⟩)
    rw [heq] at hN ⊢
    exact div_self (by exact_mod_cast hN.ne')
  · exact absurd h (lt_irrefl 0)

end ArtinDedekindLSeries.ArtinGaloisNs3036
