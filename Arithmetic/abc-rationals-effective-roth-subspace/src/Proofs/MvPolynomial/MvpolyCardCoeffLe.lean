import Proofs.NumberField.NumberFieldMvpolyPoly113
import Proofs.MvPolynomial.MvpolyPolyRingHom75
import Proofs.MvPolynomial.MvpolyFinsetOption4

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs5038.AuxNs609
open Fintype (card)

namespace AuxNs3970

theorem aux_le_lem_9693 (h : ℕ) :
    ∀ k : ℕ, 16 * (aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := aux_le_lem_9693 h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem aux_le_lem_9503 {d g : ℕ} (hd : d ≤ g) :
    aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[d] (2 * g + 1) ≤ auxDef_9174 (2 * g + 1) := by
  have h₁ := aux_le_lem_9693 (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold auxDef_9174
  calc aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[d] (2 * g + 1) ≤
        16 * (aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end AuxNs3970

theorem aux_lem_7614 : AuxNs3970 := by
  intro aux_sym_8186 roots g d σ _ x hd hx
  have hH : aux_sym_388 (2 * g + 1) (aux_sym_2335.AuxNs609.AuxNs3373.aux_sym_2463 x) :=
    aux_sym_2335.AuxNs609.AuxNs3373.aux_sym_6714 aux_sym_8186
        (by omega) (aux_sym_2335.AuxNs609.AuxNs3373.card_of_mvpoly_lem_6 aux_sym_8186 x hx)
  obtain ⟨R, hR, aux_sym_1515⟩ := aux_sym_2335.AuxNs609.AuxNs4875.mvpoly_aeval_le_lem_20 aux_sym_8186 roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (aux_sym_2335.AuxNs609.AuxNs3373.aux_sym_2463 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, aux_sym_8282, -⟩ :=
      aux_sym_8186 σ (Fin d) (aux_sym_2335.AuxNs609.AuxNs4875.aux_sym_6938^[d] (2 * g + 1)) 0 0 0
    exact aux_sym_2335.AuxNs609.AuxNs3373.aux_sym_6714 aux_sym_8186 (AuxNs3970.aux_le_lem_9503
        (by omega))
        (aux_sym_8282 R hR α)
  · have hy : (Sum.elim X (C ∘ aux_decl_325 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        aux_decl_325 (C ∘ z) := by
      rw [aux_sym_2335.AuxNs609.AuxNs3373.eq_of_ring_hom_lem_287]; rfl
    have h := aux_sym_1515 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ aux_decl_325 z)) hy
    rw [aux_sym_2335.AuxNs609.AuxNs3373.mvpoly_aeval_lem_70] at h
    simp only [aux_sym_2335.AuxNs609.AuxNs3373.aeval_lem_17] at h
    rw [← h, coeff_map]
    rfl

end aux_sym_4781.aux_sym_2335.AuxStruct14
