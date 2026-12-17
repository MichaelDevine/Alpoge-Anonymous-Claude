import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLe3
import Proofs.Scheme.MeasureSchemeNumberFieldBijective
noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open Module NumberField KaehlerDifferential AuxNs2369
open Scheme (aux_sym_8954)
open scoped ENNReal NNReal
namespace AuxNs6064
theorem finrank_eq_lem {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end AuxNs6064
open AuxNs6064
theorem AuxNs6064 : auxDef_8603 := by
  intro k E _ _ C hg
  have hK := (k.aux_sym_4681 E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.AuxNs2892 k.toAuxStruct70 E C t ht
  obtain ⟨hex, hb⟩ := AuxNs1450.aux_lem_12078 k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.aux_sym_2928 = g := finrank_eq_lem ((k.aux_sym_4098 E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨finrank_eq_lem (AuxNs1481.aux_lem_472 C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact finrank_eq_lem (AuxNs1481.aux_lem_472 C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end aux_sym_5167.AuxNs6225.aux_sym_956
