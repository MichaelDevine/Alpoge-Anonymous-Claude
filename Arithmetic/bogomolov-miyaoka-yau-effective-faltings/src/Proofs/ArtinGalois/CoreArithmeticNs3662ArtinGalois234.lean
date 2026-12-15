import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisNs2978

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def artinGaloisDef_234 (φ : CoreArithmeticValuesNs2 k F F') : CoreArithmeticValuesNs2 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def ArtinGaloisStruct20 (_φ : CoreArithmeticValuesNs2 k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : CoreArithmeticValuesNs2 k F F') : AddCommGroup (ArtinGaloisStruct20 φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : CoreArithmeticValuesNs2 k F F') : Module F (ArtinGaloisStruct20 φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : CoreArithmeticValuesNs2 k F F') : Module k (ArtinGaloisStruct20 φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : CoreArithmeticValuesNs2 k F F') : IsScalarTower k F (ArtinGaloisStruct20 φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def artinGaloisDef_786 (φ : CoreArithmeticValuesNs2 k F F') : Derivation k F (ArtinGaloisStruct20 φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def artinGaloisDef_758 (φ : CoreArithmeticValuesNs2 k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (artinGaloisDef_786 φ).liftKaehlerDifferential ω

private theorem artin_galois_eq_lem_8282 (φ : CoreArithmeticValuesNs2 k F F') (s : F) :
    artinGaloisDef_758 φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (artinGaloisDef_786 φ).liftKaehlerDifferential_comp_D s

private theorem artin_galois_eq_zero_lem_648 (φ : CoreArithmeticValuesNs2 k F F') : artinGaloisDef_758 φ 0 = 0 :=
  map_zero (artinGaloisDef_786 φ).liftKaehlerDifferential

private theorem artin_galois_eq_lem_3936 (φ : CoreArithmeticValuesNs2 k F F') (ω η : Ω[F⁄k]) :
    artinGaloisDef_758 φ (ω + η) = artinGaloisDef_758 φ ω + artinGaloisDef_758 φ η :=
  map_add (artinGaloisDef_786 φ).liftKaehlerDifferential ω η

private theorem artin_galois_eq_lem_260 (φ : CoreArithmeticValuesNs2 k F F') (a : F) (ω : Ω[F⁄k]) :
    artinGaloisDef_758 φ (a • ω) = φ.σ a • artinGaloisDef_758 φ ω :=
  (artinGaloisDef_786 φ).liftKaehlerDifferential.map_smul a ω

private theorem artin_galois_eq_lem_1796 (φ : CoreArithmeticValuesNs2 k F F') (c : k) (ω : Ω[F⁄k]) :
    artinGaloisDef_758 φ (c • ω) = φ.τ c • artinGaloisDef_758 φ ω := by
  rw [← algebraMap_smul F c ω, artin_galois_eq_lem_260, φ.comm, algebraMap_smul]

private theorem artin_galois_eq_lem_9716 (φ : CoreArithmeticValuesNs2 k F F') (ψ : CoreArithmeticValuesNs2 k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : artinGaloisDef_758 ψ (artinGaloisDef_758 φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [artin_galois_eq_lem_8282, artin_galois_eq_lem_8282, h]
  | zero => rw [artin_galois_eq_zero_lem_648, artin_galois_eq_zero_lem_648]
  | add x y _ _ hx hy => rw [artin_galois_eq_lem_3936, artin_galois_eq_lem_3936, hx, hy]
  | smul a x _ hx => rw [artin_galois_eq_lem_260, artin_galois_eq_lem_260, h, hx]

private def mvpolyPolyDef_264 (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : Place k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem artin_galois_mem_lem_700 (φ : CoreArithmeticValuesNs2 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ mvpolyPolyDef_264 k F) : artinGaloisDef_758 φ ω ∈ mvpolyPolyDef_264 k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.convex_measure_le_lem_14 (artinGaloisDef_234 φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [Place.convex_measure_le_lem_14, ValuationSubring.mem_comap] at hr
    simpa [artinGaloisDef_234] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => artinGaloisDef_758 φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.convex_measure_le_lem_14 (artinGaloisDef_234 φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [artin_galois_eq_lem_260, artin_galois_eq_lem_8282]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [artin_galois_eq_zero_lem_648]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [artin_galois_eq_lem_3936]
    exact add_mem hx hy

private theorem artin_galois_mem_lem_728 (φ : CoreArithmeticValuesNs2 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ submoduleDef_60 k F) : artinGaloisDef_758 φ ω ∈ submoduleDef_60 k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (artin_galois_mem_lem_700 φ hx)
  | zero => rw [artin_galois_eq_zero_lem_648]; exact zero_mem _
  | add x y _ _ hx hy => rw [artin_galois_eq_lem_3936]; exact add_mem hx hy
  | smul c x _ hx => rw [artin_galois_eq_lem_1796]; exact Submodule.smul_mem _ _ hx

private noncomputable def artinGaloisDef_672 (φ : CoreArithmeticValuesNs2 k F F') : submoduleDef_60 k F ≃+ submoduleDef_60 k F' where
  toFun ω := ⟨artinGaloisDef_758 φ ω, artin_galois_mem_lem_728 φ ω.2⟩
  invFun η := ⟨artinGaloisDef_758 (artinGaloisDef_234 φ) η, artin_galois_mem_lem_728 (artinGaloisDef_234 φ) η.2⟩
  left_inv ω := Subtype.ext (artin_galois_eq_lem_9716 φ (artinGaloisDef_234 φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (artin_galois_eq_lem_9716 (artinGaloisDef_234 φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (artin_galois_eq_lem_3936 φ ω η)

private theorem finrank_mem_lem_8 (φ : CoreArithmeticValuesNs2 k F F') : genus k F' = genus k F := by
  unfold genus
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (artinGaloisDef_672 φ) φ.τ.bijective fun c ω => Subtype.ext
      (artin_galois_eq_lem_1796 φ c ω)]

private theorem matrix_linear_mem_lem_1868 (φ : CoreArithmeticValuesNs2 k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem artin_galois_prop_lem_2080 (φ : CoreArithmeticValuesNs2 k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem artin_galois_eq_lem_2266 [hF : MatrixLinearNs232 k F] (φ : CoreArithmeticValuesNs2 k F F') : MatrixLinearNs232 k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.prime_spectrum_abs_mem_lem
  refine ⟨hF.val_fld_182, hF.val_fld_5046, φ.σ x, artin_galois_prop_lem_2080 φ hx, ?_⟩
  have h_step_hyp_16948 : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := matrix_linear_mem_lem_1868 (artinGaloisDef_234 φ) (φ.σ x) hb
    simpa [artinGaloisDef_234] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => matrix_linear_mem_lem_1868 φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, h_step_hyp_16948 b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end ArtinGaloisNs2978

theorem artin_galois_eq_lem_6884 : IsArtinGaloisEqPred732 := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨ArtinGaloisNs2978.artin_galois_eq_lem_2266 φ, ArtinGaloisNs2978.finrank_mem_lem_8 φ⟩

end Arithmetic2.CoreArithmeticNs3662
