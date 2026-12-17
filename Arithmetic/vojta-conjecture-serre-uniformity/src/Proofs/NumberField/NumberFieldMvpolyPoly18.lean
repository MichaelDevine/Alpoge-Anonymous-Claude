import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.NumberField.NumberFieldMvpolyAlgHom6
import Proofs.NumberField.NumberFieldMvpolyPoly29

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

def mvpolyPolyAlgHomDef_18 (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → AuxNs4315 g W → AuxNs4315 g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ W = 0 →
  AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c) T Θ W → mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ f ≠ 0 →
  mvpolyPolyEvalDef_14 c t ϑ W = 0 → mvpolyDef_257 (G g) (G g * H) t ∨ mvpolyPolyEvalDef_14 c t ϑ f ≠ 0

def auxDef_831 : Prop := AuxNs4162 → ∀ a G, AuxNs6762 a G → AuxNs3634 G → numberFieldSumDef_3 G → mvpolyPolyAlgHomDef_18 G^[3]
end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
