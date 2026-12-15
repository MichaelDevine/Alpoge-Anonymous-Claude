module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open Arithmetic2.V Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace CoreArithmeticNs1744

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, zmodDef_48⟩ := hx
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, zmodDef_48⟩

theorem matrix_linear_prop_lem_2232 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (E : ArtinGaloisNs758) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, AlgOfSize g E.y (D (E.y i))) (hx : AlgOfSize g E.y x) :
    AlgOfSize (G (G g)) E.y (D x / x) := by
  obtain ⟨h_step_hyp_25158, -, -, -, -, -, -, h_step_hyp_4118, -⟩ := hL
  have h_coeff_ne_zero_hyp_14 : AlgOfSize (G g) E.y (D x) := h_step_hyp_4118 E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : AlgOfSize (G g) E.y x⁻¹ := (h_step_hyp_25158 E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (h_step_hyp_25158 E (G g) _ _ h_coeff_ne_zero_hyp_14 hinv).2.1

end CoreArithmeticNs1744

theorem matrix_eq_lem_3012 : IsCoreArithmeticEqPred1294 := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, AlgOfSize (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => CoreArithmeticNs1744.matrix_linear_prop_lem_2232 hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.core_arithmetic_le_lem_262 2 g)
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G^[3] g) E.y (abelianHeightsDef_608 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨CoreArithmeticNs1744.artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_36 _).le diff_det_eq_of_matrix_lem_6, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
