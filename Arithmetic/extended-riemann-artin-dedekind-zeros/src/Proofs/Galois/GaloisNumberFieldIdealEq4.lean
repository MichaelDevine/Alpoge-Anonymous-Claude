module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open scoped Pointwise

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_3755 {p : ℕ} (h : 0 < idealAlgHomPrimeDef L 1 p) : idealAlgHomPrimeDef L 1 p = 1 := by
  classical
  unfold idealAlgHomPrimeDef at h ⊢
  split_ifs at h ⊢ with hp
  · have hN : 0 < Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} := by
      by_contra hN
      have h0 : Nat.card {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
          IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P} = 0 := by omega
      rw [h0] at h
      simp at h
    obtain ⟨⟨P₀, hP₀, hF₀⟩⟩ := (Nat.card_pos_iff.mp hN).1
    have aux_sym_3246 : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L), IsArithFrobAt ℤ (1 : L ≃ₐ[ℚ] L) P := by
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
      Nat.card_congr (Equiv.subtypeEquivRight fun P => ⟨fun hP => hP.1, fun hP => ⟨hP, aux_sym_3246 P hP⟩⟩)
    rw [heq] at hN ⊢
    exact div_self (by exact_mod_cast hN.ne')
  · exact absurd h (lt_irrefl 0)

end aux_sym_10207.AuxNs6602
