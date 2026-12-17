import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IntermediateFieldDerivationNs60

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def ringHomDef_17 (φ : AuxNs1877 k F F') : AuxNs1877 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def auxDef_456 (_φ : AuxNs1877 k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : AuxNs1877 k F F') : AddCommGroup (auxDef_456 φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : AuxNs1877 k F F') : Module F (auxDef_456 φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : AuxNs1877 k F F') : Module k (auxDef_456 φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : AuxNs1877 k F F') : IsScalarTower k F (auxDef_456 φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def derivationKaehlerDef (φ : AuxNs1877 k F F') : Derivation k F (auxDef_456 φ) where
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

private noncomputable def auxDef_6512 (φ : AuxNs1877 k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (derivationKaehlerDef φ).liftKaehlerDifferential ω

private theorem kaehler_eq_lem_14 (φ : AuxNs1877 k F F') (s : F) :
    auxDef_6512 φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (derivationKaehlerDef φ).liftKaehlerDifferential_comp_D s

private theorem aux_eq_zero_lem_1492 (φ : AuxNs1877 k F F') : auxDef_6512 φ 0 = 0 :=
  map_zero (derivationKaehlerDef φ).liftKaehlerDifferential

private theorem aux_eq_lem_6323 (φ : AuxNs1877 k F F') (ω η : Ω[F⁄k]) :
    auxDef_6512 φ (ω + η) = auxDef_6512 φ ω + auxDef_6512 φ η :=
  map_add (derivationKaehlerDef φ).liftKaehlerDifferential ω η

private theorem aux_eq_lem_506 (φ : AuxNs1877 k F F') (a : F) (ω : Ω[F⁄k]) :
    auxDef_6512 φ (a • ω) = φ.σ a • auxDef_6512 φ ω :=
  (derivationKaehlerDef φ).liftKaehlerDifferential.map_smul a ω

private theorem aux_eq_lem_3002 (φ : AuxNs1877 k F F') (c : k) (ω : Ω[F⁄k]) :
    auxDef_6512 φ (c • ω) = φ.τ c • auxDef_6512 φ ω := by
  rw [← algebraMap_smul F c ω, aux_eq_lem_506, φ.comm, algebraMap_smul]

private theorem aux_eq_lem_15287 (φ : AuxNs1877 k F F') (ψ : AuxNs1877 k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : auxDef_6512 ψ (auxDef_6512 φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [kaehler_eq_lem_14, kaehler_eq_lem_14, h]
  | zero => rw [aux_eq_zero_lem_1492, aux_eq_zero_lem_1492]
  | add x y _ _ hx hy => rw [aux_eq_lem_6323, aux_eq_lem_6323, hx, hy]
  | smul a x _ hx => rw [aux_eq_lem_506, aux_eq_lem_506, h, hx]

private def auxDef_2459 (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : aux_sym_9762 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem aux_mem_lem_1385 (φ : AuxNs1877 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ auxDef_2459 k F) : auxDef_6512 φ ω ∈ auxDef_2459 k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.aux_sym_166 (ringHomDef_17 φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [aux_sym_9762.aux_sym_166, ValuationSubring.mem_comap] at hr
    simpa [ringHomDef_17] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => auxDef_6512 φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.aux_sym_166 (ringHomDef_17 φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [aux_eq_lem_506, kaehler_eq_lem_14]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [aux_eq_zero_lem_1492]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [aux_eq_lem_6323]
    exact add_mem hx hy

private theorem aux_mem_lem_1433 (φ : AuxNs1877 k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ kaehlerSubmoduleDef k F) : auxDef_6512 φ ω ∈ kaehlerSubmoduleDef k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (aux_mem_lem_1385 φ hx)
  | zero => rw [aux_eq_zero_lem_1492]; exact zero_mem _
  | add x y _ _ hx hy => rw [aux_eq_lem_6323]; exact add_mem hx hy
  | smul c x _ hx => rw [aux_eq_lem_3002]; exact Submodule.smul_mem _ _ hx

private noncomputable def auxDef_5812 (φ : AuxNs1877 k F F') : kaehlerSubmoduleDef k F ≃+ kaehlerSubmoduleDef k F' where
  toFun ω := ⟨auxDef_6512 φ ω, aux_mem_lem_1433 φ ω.2⟩
  invFun η := ⟨auxDef_6512 (ringHomDef_17 φ) η, aux_mem_lem_1433 (ringHomDef_17 φ) η.2⟩
  left_inv ω := Subtype.ext (aux_eq_lem_15287 φ (ringHomDef_17 φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (aux_eq_lem_15287 (ringHomDef_17 φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (aux_eq_lem_6323 φ ω η)

private theorem aux_sym_9579 (φ : AuxNs1877 k F F') : aux_sym_2928 k F' = aux_sym_2928 k F := by
  unfold aux_sym_2928
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (auxDef_5812 φ) φ.τ.bijective fun c ω => Subtype.ext
      (aux_eq_lem_3002 φ c ω)]

private theorem aux_mem_lem_1837 (φ : AuxNs1877 k F F') (x : F) {a : F}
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

private theorem aux_lem_22241 (φ : AuxNs1877 k F F') {x : F} (hx : Transcendental k x) :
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

private theorem aux_lem_7352 [hF : AuxNs699 k F] (φ : AuxNs1877 k F F') : AuxNs699 k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.aux_sym_1031
  refine ⟨hF.fld_78, hF.fld_2218, φ.σ x, aux_lem_22241 φ hx, ?_⟩
  have h_step_14939 : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := aux_mem_lem_1837 (ringHomDef_17 φ) (φ.σ x) hb
    simpa [ringHomDef_17] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => aux_mem_lem_1837 φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, h_step_14939 b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end IntermediateFieldDerivationNs60

theorem aux_lem_21964 : auxDef_4505 := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨IntermediateFieldDerivationNs60.aux_lem_7352 φ, IntermediateFieldDerivationNs60.aux_sym_9579 φ⟩

end aux_sym_5167.AuxNs6291
