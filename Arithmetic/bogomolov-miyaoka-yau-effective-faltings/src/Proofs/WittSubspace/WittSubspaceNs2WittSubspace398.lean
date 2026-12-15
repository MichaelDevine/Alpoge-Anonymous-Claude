import Proofs.WittSubspace.WittSubspaceNs2FinPlaceStruct2

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open NumberField IsDedekindDomain DynamicalSetting

namespace WittSubspaceNs318

def wittSubspaceDef_398 (σ : ArtinGaloisStruct462 →+* ℂ) : AbsoluteValue ArtinGaloisStruct462 ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma witt_subspace_eq_of_inf_place_lem_56 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (w : InfinitePlace E) :
    ∃ σ : ArtinGaloisStruct462 →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := ArtinGaloisStruct462)
  refine ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[E] ℂ).commutes a

lemma witt_subspace_eq_of_fin_place_lem_88 {E : Type} [Field E] [NumberField E] [Algebra E ArtinGaloisStruct462] (w : FinitePlace E) :
    ∃ f : AbsoluteValue ArtinGaloisStruct462 ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E ArtinGaloisStruct462 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := ArtinGaloisStruct462)
  let ψ : ArtinGaloisStruct462 →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue ArtinGaloisStruct462 ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E ArtinGaloisStruct462 a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end WittSubspaceNs318

open WittSubspaceNs318 in
theorem inf_place_fin_place_norm_eq_lem : WittSubspaceNs318 := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => witt_subspace_eq_of_inf_place_lem_56 w
  choose f hf hn using fun w : FinitePlace E => witt_subspace_eq_of_fin_place_lem_88 w
  refine ⟨⟨fun w => wittSubspaceDef_398 (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end Arithmetic2.Parshin.WittSubspaceNs2
