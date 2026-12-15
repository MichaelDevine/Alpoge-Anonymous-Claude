module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry SchemesCurvesNs610

private theorem schemes_curves_prop_lem_184 {k : Type} [Field k] (V : SchemesCurvesNs610 k)
    (U : V.X.Opens) (s : Γ(V.X, U)) (hη : genericPoint V.X ∈ U) {x : V.X} (hx : x ∈ U) :
    PolynomialRingsNs314 x (V.X.presheaf.germ U (genericPoint V.X) hη s) := by
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact ⟨V.X.presheaf.germ U x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx s⟩

private theorem schemes_curves_mem_lem_404 {k : Type} [Field k] (V : SchemesCurvesNs610 k)
    (y : V.K) : ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ ∀ x ∈ U, PolynomialRingsNs314 x y := by
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq y
  exact ⟨U, hU, fun x hx => schemes_curves_prop_lem_184 V U s hU hx⟩

private theorem schemes_curves_prop_lem_1016 {k : Type} [Field k] [NumberField k]
    (V : SchemesCurvesNs610 k) (x : V.X) (q : ℚ) : PolynomialRingsNs314 x (algebraMap ℚ V.K q) := by
  have h : algebraMap ℚ V.K q =
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial (V.const (q : k)) := by
    rw [eq_ratCast (algebraMap ℚ V.K) q, ← map_ratCast (algebraMap k V.K) q, V.algebraMap_eq]
    rfl
  rw [h]
  exact schemes_curves_prop_lem_184 V ⊤ _ trivial trivial

theorem schemes_curves_eq_lem_352 : SchemesCurvesStruct142 := by
  intro k _ _ V A hA
  obtain ⟨s, rfl⟩ := hA
  choose U h_mem_hyp_1120 hU using schemes_curves_mem_lem_404 V
  refine ⟨⟨⋃ y ∈ s, ((U y : Set V.X))ᶜ,
    isClosed_biUnion_finset fun y _ => (U y).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ ((⊤ : TopologicalSpace.Closeds V.X) : Set V.X) := trivial
    rw [← h] at hη
    obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.mp hη
    exact hy (h_mem_hyp_1120 y)
  · intro x hx a ha
    have hxU : ∀ y ∈ s, x ∈ U y := fun y hy => by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨y, hy, hn⟩)
    induction ha using Algebra.adjoin_induction with
    | mem y hy => exact hU y x (hxU y hy)
    | algebraMap q => exact schemes_curves_prop_lem_1016 V x q
    | add y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.add_mem hy hz
    | mul y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.mul_mem hy hz

end Arithmetic2.V.SchemeSetting
