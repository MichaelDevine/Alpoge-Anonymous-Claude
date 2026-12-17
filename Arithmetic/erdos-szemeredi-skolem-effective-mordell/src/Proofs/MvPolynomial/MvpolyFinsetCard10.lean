module
public import Proofs.Derivation.DerivationMvpolyLog
public import Proofs.Derivation.DerivationMvpolyMatrixLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.aux_sym_10678.AuxNs6472.MvpolyFinsetNs4 (eq_of_mvpoly_lem_133 le_of_mvpoly_lem_131 sum_le_of_mvpoly_finset_lem_16 aux_lem_10125)
open Fintype (card)

namespace AuxNs4063

def aux_sym_5974 (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem mvpoly_eq_lem_221 {σ : Type} (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, aux_lem_10125]
  rfl

theorem aux_lem_5959 {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    aux_sym_270 N b (aux_sym_5974 s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (le_of_mvpoly_lem_131 _ _).trans ?_
    rw [eq_of_mvpoly_lem_133, mvpoly_eq_lem_221, mul_one]
    refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, mvpolyCoeffSumDef_18 (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (le_of_mvpoly_lem_131 _ _).trans (by rw [mvpoly_eq_lem_221, mvpoly_eq_lem_221])
      _ = s := by simp

theorem option_aeval_lem_2 {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (aux_sym_5974 s) =
      -(∑ i, x i * w i) * z := by
  simp [aux_sym_5974, map_sum]

theorem aux_le_lem_6138 (a L : ℕ) : L + 2 + aux_sym_4185 a 1 + aux_sym_4185 (a + 2) 1 ≤ L + aux_sym_4185 a 2 := by
  simp only [aux_sym_4185, pow_one]
  nlinarith

end AuxNs4063

open AuxNs4063 in
theorem aux_sym_5104 : AuxNs4063 := by
  intro h_step_30786 h_step_28508 _ h_step_7441 aux_sym_5794 hInv h_step_49297 h_step_10315 F _ 𝒢 a X L f v hR hf aux_sym_6589
  obtain ⟨hsa, h_step_4123, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have aux_sym_5406 : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, h_step_17269, h_step_17208, h_step_37183⟩ := h_step_49297 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have h_step_55073 : ∀ o, 𝒢.aux_sym_8954 X (L + 1) (y o) := by
    rintro (_ | i)
    · exact h_step_30786 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (h_step_28508 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.aux_sym_8954 X (L + 1 + aux_sym_4185 a 1) (aeval y (pderiv o Q)) := fun o =>
    h_step_7441 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard h_step_55073 (h_step_17269 o)
  have h_step_14730 : 𝒢.AuxNs1374 a X (L + 1 + aux_sym_4185 a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (aux_lem_30828 hX1 le_rfl (aux_sym_7553 ?_) hs)⟩
    have := aux_le_lem_6138 a L
    rw [aux_eq_lem_4160]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    aux_sym_5794 F 𝒢 a X (L + 1 + aux_sym_4185 a 1) _ h_step_14730 (hw none) h_step_37183
  have hui : 𝒢.aux_sym_8954 X (L + 1 + aux_sym_4185 a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + aux_sym_4185 a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← h_step_10315 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v h_step_17208, mul_assoc, mul_inv_cancel₀ h_step_37183, mul_one]
  have h_step_33323 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.aux_sym_8954 X (L + 2 + aux_sym_4185 a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact h_step_30786 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact h_step_30786 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (aux_sym_6589 i)
    · exact h_step_30786 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have h_step_24792 : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + aux_sym_4185 a 1) :=
    (show 3 ≤ size 1 by decide).trans (aux_sym_7553 (by omega))
  have h_step_18188 : 𝒢.s ≤ X ^ size (L + 2 + aux_sym_4185 a 1) :=
    ((aux_le_lem_131 _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := h_step_7441 F 𝒢 (a + 2) X (L + 2 + aux_sym_4185 a 1) _ _ (aux_sym_5974 𝒢.s) (by omega)
    (by omega) hX h_step_24792 h_step_33323 (aux_lem_5959 hsize h_step_18188)
  rw [option_aeval_lem_2, ← hvf] at key
  exact h_step_30786 F 𝒢 X _ X _ _ hX1 le_rfl (aux_le_lem_6138 a L) key

end aux_sym_5167.V.AuxNs1303
