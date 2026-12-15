import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 IntermediateField

namespace ArtinGaloisNs272

theorem artin_galois_eq_lem_10074 (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [MatrixLinearNs232 k₀ F₀] : ∃ z : Finset F₀, adjoin k₀ (z : Set F₀) = ⊤ := by
  classical
  obtain ⟨x, -, hfin⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k₀) (F := F₀)
  have : IsNoetherian (adjoin k₀ {x}) F₀ := IsNoetherian.iff_fg.mpr hfin
  obtain ⟨t, ht⟩ := (⊤ : IntermediateField (adjoin k₀ {x}) F₀).fg_of_noetherian
  refine ⟨insert x t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, ht, restrictScalars_top]

theorem matrix_linear_mem_lem_1868 {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) {z : Set F₀}
    (hz : adjoin k₀ z = ⊤) (y : F₀) : Φ y ∈ adjoin k (Φ '' z) := by
  have hy : y ∈ adjoin k₀ z := hz ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ (Set.mem_image_of_mem _ hx)
  | algebraMap x => rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem artin_galois_prop_lem_1268 {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) (z : Finset F₀)
    (hz : adjoin k (Φ '' (z : Set F₀)) = ⊤) :
    MatrixLinearNs2860 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => φ) fun _ => Φ where
  const := TensorLiouvilleNs154.tensor_liouville_eq_lem_142 _ fun _ => φ
  hom := TensorLiouvilleNs154.tensor_liouville_eq_lem_142 _ fun _ => Φ
  comm c := .of_forall fun _ => hc c
  gen := ⟨z, .of_forall fun _ => hz⟩

end ArtinGaloisNs272

theorem artin_galois_eq_lem_2688 : IsArtinGaloisEqPred1388 := by
  intro hL k₀ F₀ _ _ _ _
  obtain ⟨z, hz⟩ := ArtinGaloisNs272.artin_galois_eq_lem_10074 k₀ F₀
  refine ⟨fun k _ _ i => ?_, fun i j hj => ?_⟩
  · let _ : Algebra k₀ k := i.toAlgebra
    obtain ⟨F, _, _, _, _, _, _, hF, htop, -⟩ := hL.val_fld_3606 k₀ F₀ k
    have hc : ∀ c, algebraMap F₀ F (algebraMap k₀ F₀ c) = algebraMap k F (i c) := fun c => by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k₀ k F]
      rfl
    refine ⟨F, _, _, hF, algebraMap F₀ F, ArtinGaloisNs272.artin_galois_prop_lem_1268 i _ hc z ?_⟩
    rw [eq_top_iff, ← htop, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact ArtinGaloisNs272.matrix_linear_mem_lem_1868 i _ hc hz y
  · refine ArtinGaloisNs272.artin_galois_prop_lem_1268 i j.toRingHom hj z ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := j.surjective y
    exact ArtinGaloisNs272.matrix_linear_mem_lem_1868 i j.toRingHom hj hz x

end Arithmetic2.Parshin.CoreArithmeticNs48
