module

public import Proofs.ArtinGalois.MatrixLinearNs1798Rep

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

variable {G : Type*} [Group G]

theorem artin_galois_le_lem_1776 {H H' : Subgroup G} (h : H ≤ H') : matrixZmodDef_34 H' ≤ matrixZmodDef_34 H :=
  fun f hf x hx g => hf x (h hx) g

theorem artin_galois_eq_lem_6154 (H₁ H₂ : Subgroup G) :
    matrixZmodDef_34 H₁ ⊓ matrixZmodDef_34 H₂ = matrixZmodDef_34 (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨artin_galois_le_lem_1776 le_sup_left hf, artin_galois_le_lem_1776 le_sup_right hf⟩

theorem artin_galois_mem_lem_1008 (H : Subgroup G) (g : G) : ∀ f ∈ matrixZmodDef_34 H, repDef g f ∈ matrixZmodDef_34 H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem artin_galois_mem_lem_428 (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, repDef x f = f) :
    f ∈ matrixZmodDef_34 H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem artin_galois_le_lem_1500 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    artinGaloisDef_436 L M ≤ artinGaloisDef_436 K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem artin_galois_eq_lem_604 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : artinGaloisDef_436 K M = artinGaloisDef_1488 K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end ArtinDedekindLSeries.MatrixLinearNs1798
