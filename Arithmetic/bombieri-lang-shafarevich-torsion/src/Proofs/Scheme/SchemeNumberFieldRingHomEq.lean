import Proofs.Scheme.SchemeRingHomEq

namespace AuxNs372

open NumberField AuxNs1944 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : AuxStruct297}

theorem aux_lem_8912 {A : AuxNs4256 K} (P : AuxStruct92 A) :
    ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of aux_sym_4014)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.aux_decl_92 x))
  have hr : Set.range P.aux_decl_92 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.aux_decl_92 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.aux_decl_92 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K aux_sym_4014) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact AuxNs335.eq_of_ring_hom_lem_393 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => aux_sym_3628.ext ?_⟩
  show schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92 = _
  rw [← e, ← Category.assoc, schemeRingHomDef_27, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y := congrArg (fun f : CommRingCat.of K ⟶ .of aux_sym_4014 => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end AuxNs372
