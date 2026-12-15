module
public import Proofs.PolynomialRings.SharpFormMvpolyPolySum
public import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs506 (mvpoly_poly_supp_le_lem_90 mvpoly_poly_le_lem_272 sum_le_of_mvpoly_poly_lem_54 mvpoly_poly_supp_eq_zero_lem_6)
open Fintype (card)

namespace PolynomialRingsNs1396

def mvpoly_poly_eq_lem_1410 (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem mvpoly_poly_le_lem_334 {σ : Type} (i : σ) : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, mvpoly_poly_supp_eq_zero_lem_6]
  rfl

theorem polynomial_rings_prop_lem_354 {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    ConvexMeasurePermNs N b (mvpoly_poly_eq_lem_1410 s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_90, mvpoly_poly_le_lem_334, mul_one]
    refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, mvpolyPolySuppDef_48 (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (mvpoly_poly_le_lem_272 _ _).trans (by rw [mvpoly_poly_le_lem_334, mvpoly_poly_le_lem_334])
      _ = s := by simp

theorem sum_eq_lem_788 {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (mvpoly_poly_eq_lem_1410 s) =
      -(∑ i, x i * w i) * z := by
  simp [mvpoly_poly_eq_lem_1410, map_sum]

theorem polynomial_rings_le_lem_1138 (a L : ℕ) : L + 2 + sumDef_256 a 1 + sumDef_256 (a + 2) 1 ≤ L + sumDef_256 a 2 := by
  simp only [sumDef_256, pow_one]
  nlinarith

end PolynomialRingsNs1396

open PolynomialRingsNs1396 in
theorem polynomial_rings_eq_lem_3292 : PolynomialRingsNs1396 := by
  intro h_step_hyp_34918 h_step_hyp_32340 _ h_step_hyp_8452 InfPlacePrimeCardStruct hInv h_step_hyp_55670 h_step_hyp_11722 F _ 𝒢 a X L f v hR hf core_arithmetic_eq_lem_15176
  obtain ⟨hsa, h_lt_hyp_154, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have deriv_coeff_nat_deg_le_lem_6 : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, h_step_hyp_19510, h_ne_zero_hyp_604, h_step_hyp_42156⟩ := h_step_hyp_55670 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have h_step_hyp_62204 : ∀ o, 𝒢.MatrixLinearNs2330 X (L + 1) (y o) := by
    rintro (_ | i)
    · exact h_step_hyp_34918 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (h_step_hyp_32340 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.MatrixLinearNs2330 X (L + 1 + sumDef_256 a 1) (aeval y (pderiv o Q)) := fun o =>
    h_step_hyp_8452 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard h_step_hyp_62204 (h_step_hyp_19510 o)
  have h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a X (L + 1 + sumDef_256 a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (core_arithmetic_le_lem_6308 hX1 le_rfl (polynomial_rings_le_lem_1326 ?_) hs)⟩
    have := polynomial_rings_le_lem_1138 a L
    rw [polynomial_rings_eq_lem_1754]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    InfPlacePrimeCardStruct F 𝒢 a X (L + 1 + sumDef_256 a 1) _ h_le_hyp_4028 (hw none) h_step_hyp_42156
  have hui : 𝒢.MatrixLinearNs2330 X (L + 1 + sumDef_256 a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + sumDef_256 a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← h_step_hyp_11722 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v h_ne_zero_hyp_604, mul_assoc, mul_inv_cancel₀ h_step_hyp_42156, mul_one]
  have h_step_hyp_37734 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.MatrixLinearNs2330 X (L + 2 + sumDef_256 a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact h_step_hyp_34918 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact h_step_hyp_34918 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (core_arithmetic_eq_lem_15176 i)
    · exact h_step_hyp_34918 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have h_card_le_hyp_198 : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + sumDef_256 a 1) :=
    (show 3 ≤ size 1 by decide).trans (polynomial_rings_le_lem_1326 (by omega))
  have h_le_hyp_5052 : 𝒢.s ≤ X ^ size (L + 2 + sumDef_256 a 1) :=
    ((abelian_heights_le_lem_18 _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := h_step_hyp_8452 F 𝒢 (a + 2) X (L + 2 + sumDef_256 a 1) _ _ (mvpoly_poly_eq_lem_1410 𝒢.s) (by omega)
    (by omega) hX h_card_le_hyp_198 h_step_hyp_37734 (polynomial_rings_prop_lem_354 hsize h_le_hyp_5052)
  rw [sum_eq_lem_788, ← hvf] at key
  exact h_step_hyp_34918 F 𝒢 X _ X _ _ hX1 le_rfl (polynomial_rings_le_lem_1138 a L) key

end Arithmetic2.V.SharpForm
