module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank12
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open CategoryTheory AlgebraicGeometry MonObj NumberField AuxNs4886 Dual

def auxDef_7089 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AuxNs6036 L} (𝒩 : AuxNs4412 A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.aux_sym_7162 ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.aux_sym_7162

def intermediateFieldNumberFieldDef_5 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AuxNs6036 K)
  (m : AuxNs1953 K A.auxDef_212 A.dim) (𝒩 : AuxNs4412 A (𝓞 K)), m.AuxNs315 →
  auxDef_7089 𝒩 ∨ IsProper 𝒩.hom → ∀ H, auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) H ↔
    AuxNs50 K A.auxDef_212 fun L' K' _ _ _ _ _ => auxDef_3860 m (smoothMultipliers_2 L' (𝓞 L') (m.kaehlerAlgHomCoeffDef L' K')) H

def auxDef_9096 (C : ℕ → ℕ → ℕ → ℕ) : Prop := intermediateFieldNumberFieldFinrankDef_63 C fun K _ _ A m H =>
  ∀ 𝒩 : AuxNs4412 A (𝓞 K), auxDef_7089 𝒩 ∨ IsProper 𝒩.hom →
    auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef K A.auxDef_212)) H

end aux_sym_5167.aux_sym_6953.AuxNs4104
