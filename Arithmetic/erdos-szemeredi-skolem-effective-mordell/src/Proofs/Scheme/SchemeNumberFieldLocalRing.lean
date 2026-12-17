module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
open CategoryTheory AlgebraicGeometry NumberField

def schemeLocalRingRingHomDef : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AuxNs6036 L)
  (𝒩 : AuxNs4412 A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.auxDef_212)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.aux_sym_7162 → ∃ z, 𝒩.aux_sym_5398 z ⊆ Set.range ι

def schemeAlgHomDef_8 : Prop := ∀ (L : Type) [Field L] (A : AuxNs6036 L) (O : ValuationSubring A.auxDef_212),
  (∀ c : L, algebraMap L A.auxDef_212 c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def numberFieldLocalizationRingHomDef : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), IsSmoothPlaceInternal L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def schemeNumberFieldLocalizationDef : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : AuxNs6036 L)
  (𝒩 : AuxNs4412 A R), 𝒩.schemeAlgHomDef_3 → ∀ O : Subalgebra (𝓞 L) A.auxDef_212, IsSmoothPlaceInternal L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.auxDef_212 c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.aux_sym_7162

def auxDef_4823 : Prop := numberFieldLocalizationRingHomDef → schemeNumberFieldLocalizationDef

theorem local_ring_of_subalgebra_lem {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : IsSmoothPlaceInternal L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem aux_lem_24034 (hc : schemeLocalRingRingHomDef) (hk : schemeAlgHomDef_8) (aux_sym_6589 : schemeNumberFieldLocalizationDef) : AuxNs4886.AuxNs3246 := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.auxDef_212 c ∈ O
  · let O' : ValuationSubring A.auxDef_212 := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.aux_sym_7162) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := aux_sym_6589 L R S A 𝒩 hN O hO hR hL
    haveI := local_ring_of_subalgebra_lem hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs3246
