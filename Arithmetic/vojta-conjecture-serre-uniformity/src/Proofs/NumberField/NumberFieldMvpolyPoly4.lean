import Proofs.NumberField.NumberFieldMvpolyPoly15
import Proofs.NumberField.NumberFieldMvpolyAlgHom3

namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391

def auxDef_6043 : Prop := AuxNs1934.AuxNs47.intermediateFieldMvpolyAlgHomDef → ∀ a G G', AuxNs57 a G G' → numberFieldSumDef_3 G →
  AuxNs5243 a G → AuxNs321 a G → AuxNs3634 G → auxDef_13261 a G → mvpolyAlgHomCardDef_2 a G'

end aux_sym_5167.AuxNs395

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

def AuxNs4881 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → AuxNs4315 g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ W = 0 → AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ AuxNs4315 (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      mvpolyPolyEvalDef_14 (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ mvpolyPolyAlgHomDef_5 (Sum.elim c d) T Θ W₁

def auxDef_11132 : Prop := ∀ a G, AuxNs6762 a G → numberFieldSumDef_3 G → auxDef_13261 a G → AuxNs4881 a G

def auxDef_4731 : Prop := AuxNs4162 → AuxNs4848 → (∀ G, numberFieldSumDef_3 G → AuxNs6174 G) →
  mvpolyAlgHomAevalDef_31 → finsetDef_142 → AuxNs1196 → auxDef_11132 → auxDef_831 → auxDef_9053 →
  aux_sym_5167.AuxNs395.auxDef_6043

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
