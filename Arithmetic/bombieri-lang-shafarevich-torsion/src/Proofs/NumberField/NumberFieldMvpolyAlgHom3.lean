import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.NumberField.NumberFieldMvpolyAlgHom6
import Proofs.NumberField.NumberFieldMvpolyPoly18

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391 aux_sym_5167.V.AuxNs391.AuxNs4013
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.AuxNs108 (aux_sym_6738 aux_decl_136)
open Fintype (card)

def finsetDef_142 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, aux_sym_6738 𝓛 c₀ x V A →
    mvpolyFinsetAevalDef_14 (Finset.univ.map (aux_decl_202 𝓛)) (fun i => subst c₀ (aux_sym_2690 𝓛 i)) x

def AuxNs1196 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : AuxNs455 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → aux_sym_6738 𝓛 c₀ x V A →
  𝒮.AuxNs315 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.aux_sym_271 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, aux_sym_636 (algebraMap F S ∘ c) y (rename (Sum.map j id) (aux_sym_2690 𝓛 i)) = 0 ∨ i ∈ Set.range (aux_decl_202 𝓛)) ∧
      ∀ i, y (aux_decl_202 𝓛 i) = t i) →
  ∀ i l, 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def auxDef_3434 : Prop := finsetDef_142 → AuxNs1196
end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6676
