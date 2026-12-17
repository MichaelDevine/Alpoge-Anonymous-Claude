import Proofs.NumberField.NumberFieldMvpolyPoly18

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

def mvpolyPolyAlgHomDef_5 {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), AuxNs6735.mvpolyPolyCoeffDef (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def numberFieldMvpolyAlgHomDef_11 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.AuxNs32 ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.AuxNs315 c t ϑ → AlgebraicIndependent F T →
  mvpolyPolyEvalDef_14 (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → mvpolyPolyAlgHomDef_5 c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (h_step_41793 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.AuxNs315 (algebraMap F E ∘ c) t₀ h_step_41793 →
    𝒮.aux_decl_392 (algebraMap F E ∘ c) t₀ h_step_41793 (fun b k => algebraMap F E (z b k)) →
      mvpolyDef_257 (G g) (G g * (H + |h|)) t ∨ 𝒮.aux_decl_392 c t ϑ z

def auxDef_9053 : Prop := AuxNs4162 → ∀ a G, AuxNs6762 a G → mvpolyPolyAlgHomDef_18 G^[3] →
  numberFieldMvpolyAlgHomDef_11 a G^[4]
end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
