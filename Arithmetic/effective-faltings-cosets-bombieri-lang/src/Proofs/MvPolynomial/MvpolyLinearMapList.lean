module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs6053
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def linearMapListDef (Φ : ω.AuxNs1344 o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem aux_eq_lem_7628 (Φ : ω.AuxNs1344 o ξ) (g : K) : linearMapListDef Φ [] g = g := rfl

theorem eq_of_list_lem_65 (Φ : ω.AuxNs1344 o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    linearMapListDef Φ (j :: w) g = Φ.D j (linearMapListDef Φ w g) := rfl

def auxDef_9070 {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end AuxNs6053
end AuxNs3019.AuxNs3294
