import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.Neron
open scoped ENNReal NNReal Classical

namespace CoreArithmeticNs3534
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra ArtinGaloisStruct462 F] {a : L →+* ArtinGaloisStruct462} {ψ : K →+* F} {g : ℕ}
theorem mono {m : AbelianHeightsNs168 L K g} {H H' : ℝ} (l : H ≤ H') (h : IsAbelianHeightsEqPred10 m H) : IsAbelianHeightsEqPred10 m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem coeff_eq_lem_2 (m : AbelianHeightsNs168 L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem artin_galois_le_lem_16 (al : ArtinGaloisNs1014) (matrixLinearDef_184 : PolynomialRingsModelNs) (h : SchemesCurvesNs520 a ψ) (m : AbelianHeightsNs168 L K g) : LinearRecurrenceNs4 ArtinGaloisStruct462 (fun j => ψ (m.coord j)) ∧
    ∀ σ : ArtinGaloisStruct462 →+* ℂ, IsCoeffEqPred6 σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.IsCoeffNormSumEqPred (σ.comp a) :=
  have p := (al L K g).1 m
  have q := matrixLinearDef_184 L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (coeff_eq_lem_2 m) σ).trans (p.2 _)⟩
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {g C : ℕ} (matrixLinearDef_936 : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero matrixLinearDef_936
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def ConvexMeasureNs412 : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (CoreArithmeticNs316 M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end CoreArithmeticNs3534
end CanonicalHeights.P
