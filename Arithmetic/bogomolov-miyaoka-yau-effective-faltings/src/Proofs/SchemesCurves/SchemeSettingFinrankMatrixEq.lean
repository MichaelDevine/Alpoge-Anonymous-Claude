import Proofs.SchemesCurves.SchemeSettingLift
import Proofs.SchemesCurves.SchemeSettingConvexMeasureEq
noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (MatrixLinearNs2330)
open scoped ENNReal NNReal
namespace SchemesCurvesNs860
theorem finrank_matrix_eq_lem {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end SchemesCurvesNs860
open SchemesCurvesNs860
theorem SchemesCurvesNs860 : IsSchemesCurvesEqPred262 := by
  intro k E _ _ C hg
  have hK := (k.IsCombinatoricsGraphIffPred16 E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.SchemesCurvesNs404 k.toSchemesCurvesStruct36 E C t ht
  obtain ⟨hex, hb⟩ := SchemesCurvesNs196.card_subset_lem_2 k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.genus = g := finrank_matrix_eq_lem ((k.IsMvpolyPolyExistsPred114 E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨finrank_matrix_eq_lem (SchemesCurvesNs206.convex_measure_eq_of_bij_lem C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact finrank_matrix_eq_lem (SchemesCurvesNs206.convex_measure_eq_of_bij_lem C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end Arithmetic2.Parshin.SchemeSetting
