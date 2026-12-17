import Proofs.NumberField.NumberFieldPlaceFinrank28

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open NumberField IsDedekindDomain AuxNs5946

namespace AuxNs1982

def ringHomComplexNormDef_7 (σ : aux_sym_7787 →+* ℂ) : AbsoluteValue aux_sym_7787 ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma ring_hom_complex_eq_of_number_field_lem_3 {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (w : InfinitePlace E) :
    ∃ σ : aux_sym_7787 →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := aux_sym_7787)
  refine ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : aux_sym_7787 →ₐ[E] ℂ).commutes a

lemma eq_of_number_field_place_lem_16 {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (w : FinitePlace E) :
    ∃ f : AbsoluteValue aux_sym_7787 ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := aux_sym_7787)
  let ψ : aux_sym_7787 →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue aux_sym_7787 ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E aux_sym_7787 a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end AuxNs1982

open AuxNs1982 in
theorem aux_lem_2239 : AuxNs1982 := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => ring_hom_complex_eq_of_number_field_lem_3 w
  choose f hf hn using fun w : FinitePlace E => eq_of_number_field_place_lem_16 w
  refine ⟨⟨fun w => ringHomComplexNormDef_7 (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end aux_sym_5167.AuxNs6225.AuxNs9
