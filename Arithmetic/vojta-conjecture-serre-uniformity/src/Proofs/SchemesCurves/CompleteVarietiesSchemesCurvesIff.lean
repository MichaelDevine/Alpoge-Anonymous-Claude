module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

namespace Arithmetic2.CompleteVarieties

open AlgebraicGeometry TopologicalSpace Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNs120

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

private theorem schemes_curves_iff_lem_4 (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro IsConvexMeasureExistsPred82 hη
    refine IsConvexMeasureExistsPred82 (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem schemes_curves_ne_zero_lem_26 (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, IsUnitAt y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := schemes_curves_mem_lem_404 (schemes_curves_mem_lem_336 (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := schemes_curves_mem_lem_404 (schemes_curves_mem_lem_336 (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem matrix_linear_le_lem_16 (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f := by
  choose U h_mem_hyp_1120 hU using schemes_curves_ne_zero_lem_26 (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (schemes_curves_iff_lem_4 _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (h_mem_hyp_1120 f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem supp_eventually_lem (D : V.SchemesCurvesNs8) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supp_eventually_lem ⊆ Z := by
  obtain ⟨U, h_mem_hyp_1120, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', h_step_hyp_27006, hU'⟩ := schemes_curves_ne_zero_lem_26 (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (schemes_curves_iff_lem_4 _).2 fun hη => hη ⟨h_mem_hyp_1120, h_step_hyp_27006⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.schemes_curves_ne_zero_lem_142 _) y hyU.2
    have hy0 := D.schemes_curves_ne_zero_lem_142 y
    have h_lt_hyp_1032 := D.schemes_curves_ne_zero_lem_142 (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.core_arithmetic_eq_lem_90

private theorem convex_measure_prop_of_measurable_lem (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (IsConvexMeasureExistsPred82 : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (schemes_curves_iff_lem_4 _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (schemes_curves_iff_lem_4 _).1 (IsConvexMeasureExistsPred82 i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end SchemesCurvesNs120

open SchemesCurvesNs120 in
theorem schemes_curves_eq_lem_1298 : SchemesCurvesNs120 := fun _ _ _ =>
  ⟨matrix_linear_le_lem_16, supp_eventually_lem, convex_measure_prop_of_measurable_lem⟩

end Arithmetic2.CompleteVarieties
