import Proofs.NumberField.NumberFieldMvpolyRingHom13
import Proofs.Scheme.SchemeMvpolyRingHom3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero2

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294 AuxNs6036

noncomputable section

variable {K : aux_decl_563} (G : AuxNs1624 K)

instance h_step_14200 : IsCommMonObj G.X := G.comm

namespace AuxNs6481

abbrev aux_sym_3628 (R : Type) [CommRing R] [Algebra K R] : Type := Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X

variable {G} {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]

def auxDef_7842 (f : R →ₐ[K] S) : aux_sym_3628 G R →* aux_sym_3628 G S where
  toFun P := schemeDef_53 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

variable (G) in
def auxDef_12716 (R : Type) [CommRing R] [Algebra K R] : aux_sym_3628 G R →* G.base.AuxStruct13 (algebraMap K R) where
  toFun P := P ≫ G.proj.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' P Q := MonObj.mul_comp _ _ _

theorem aux_lem_477 (P : G.base.AuxStruct13 (algebraMap K R)) :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s, ∃ Q : aux_sym_3628 G (Localization.Away f),
      Q ≫ G.proj.hom.hom = schemeDef_53 (IsScalarTower.toAlgHom K R (Localization.Away f)) ≫ P := by
  classical
  choose U sec hxU h_step_6366 using G.aux_sym_8354
  choose I hI using fun x => ideal_ring_hom_iff_of_scheme_lem P.left (U x)
  refine ⟨⋃ x, (I x : Set R), ?_, fun f hf => ?_⟩
  · by_contra aux_sym_8036
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    letI : Field (R ⧸ M) := Ideal.Quotient.field M
    have : Subsingleton (Spec (.of (R ⧸ M))) := inferInstanceAs (Subsingleton (PrimeSpectrum (R ⧸ M)))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of (R ⧸ M))) := inferInstanceAs (Nonempty (PrimeSpectrum (R ⧸ M)))
    have htop : ⊤ ≤ (schemeRingHomDef_27 (Ideal.Quotient.mk M) ≫ P.left) ⁻¹ᵁ U ((schemeRingHomDef_27 (Ideal.Quotient.mk M) ≫ P.left) x₀) := by
      intro y _
      rw [Subsingleton.elim y x₀]
      exact hxU _
    have h1 := (hI _ (R ⧸ M) (Ideal.Quotient.mk M)).1 htop
    have h2 : (I ((schemeRingHomDef_27 (Ideal.Quotient.mk M) ≫ P.left) x₀) : Set R) ⊆ M := fun a ha =>
      hle (Ideal.subset_span (Set.mem_iUnion.2 ⟨_, ha⟩))
    have h3 := Ideal.map_mono (f := Ideal.Quotient.mk M) h2
    rw [Ideal.map_quotient_self, h1] at h3
    exact top_ne_bot (le_bot_iff.1 h3)
  · obtain ⟨x, hfx⟩ := Set.mem_iUnion.1 hf
    have htop : ⊤ ≤ (schemeRingHomDef_27 (algebraMap R (Localization.Away f)) ≫ P.left) ⁻¹ᵁ U x :=
      (hI x _ (algebraMap R (Localization.Away f))).2 (Ideal.eq_top_of_isUnit_mem _
        (Ideal.mem_map_of_mem _ hfx) (IsLocalization.Away.algebraMap_isUnit f))
    have hrange : Set.range (schemeRingHomDef_27 (algebraMap R (Localization.Away f)) ≫ P.left) ⊆ Set.range (U x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact htop trivial
    have hgs : IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x ≫ G.proj.hom.hom.left =
        schemeRingHomDef_27 (algebraMap R (Localization.Away f)) ≫ P.left := by
      rw [h_step_6366, IsOpenImmersion.lift_fac]
    refine ⟨Over.homMk (IsOpenImmersion.lift (U x).ι _ hrange ≫ sec x) ?_, ?_⟩
    · simp only [Over.mk_hom]
      rw [← Over.w G.proj.hom.hom, Category.assoc, reassoc_of% hgs, Over.w P]
      simp only [Over.mk_hom, schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    · apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.homMk_left, schemeDef_53, Category.assoc, IsScalarTower.coe_toAlgHom]
      exact hgs

variable {r n : ℕ} (c : G.base.AuxNs6103 (r + 1)) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
  (aux_sym_6589 : ∀ i k, c.ringHomDef_45 k (ρ i) = 0)
  (hk : ∀ k q, c.ringHomDef_45 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
    (∀ i, aeval x (ρ i) = 0) → aeval x q = 0)

variable (G) in
def aux_decl_378 : AuxNs3328 (schemeRingHomAlgHomDef c ρ aux_sym_6589 hk) G.t where
  aux_sym_3628 R _ _ := Additive (aux_sym_3628 G R)
  group R _ _ := inferInstance
  map f := (auxDef_7842 f).toAdditive
  map_id P := by
    change schemeDef_53 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [alg_hom_eq_lem_154, Category.id_comp]
  map_map f f' P := by
    change schemeDef_53 f' ≫ schemeDef_53 f ≫ Additive.toMul P = schemeDef_53 (f'.comp f) ≫ Additive.toMul P
    rw [eq_of_alg_hom_lem_131, Category.assoc]
  proj := (auxDef_12716 G _).toAdditive
  proj_map f P := by
    change (schemeDef_53 f ≫ Additive.toMul P) ≫ G.proj.hom.hom = schemeDef_53 f ≫ Additive.toMul P ≫ G.proj.hom.hom
    rw [Category.assoc]
  aux_sym_2624 := (G.aux_sym_2624 _).toAdditive
  alg_hom_fld_16 {R S} _ _ _ _ f u := by
    change schemeDef_53 f ≫ G.aux_sym_2624 _ u = G.aux_sym_2624 _ fun j => Units.map (f : R →* S) (u j)
    have h := G.ring_hom_fld_6 (algebraMap K R) (f : R →+* S) u
    have key : ∀ i : K →+* S, i = algebraMap K S → ∀ v, (G.aux_sym_2624 i v).left = (G.aux_sym_2624 (algebraMap K S) v).left := by
      rintro _ rfl _
      rfl
    rw [key _ (AlgHom.comp_algebraMap f)] at h
    apply Over.OverMorphism.ext
    simp only [schemeDef_53, Over.comp_left, Over.homMk_left]
    exact h.symm
  fld_2189 {R} _ _ _ _ h := G.fld_2189 (algebraMap K R) h
  exact {R} _ _ P := (G.exact (algebraMap K R) (Additive.toMul P)).trans
    ⟨fun ⟨u, hu⟩ => ⟨.ofMul u, hu⟩, fun ⟨u, hu⟩ => ⟨u.toMul, hu⟩⟩
  lift P := by
    obtain ⟨s, hs, h⟩ := aux_lem_477 (Additive.toMul P)
    exact ⟨s, hs, fun f hf => (h f hf).imp fun Q hQ => hQ⟩

end AuxNs6481

open AuxNs6481 in
theorem aux_lem_12221 : AuxNs6481 := by
  intro aux_sym_3943 K _ G
  obtain ⟨m, ⟨c⟩⟩ := aux_sym_3943 K G.base
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (AuxNs4536.AuxNs5806.aux_sym_356 c)
  obtain ⟨n, ρ, hh, aux_sym_6589, hk⟩ := aux_lem_11871 c
  exact ⟨r, n, ρ, schemeRingHomAlgHomDef c ρ aux_sym_6589 hk, aux_decl_378 G c ρ aux_sym_6589 hk, fun R _ _ => AddEquiv.refl _, hh,
    fun _ => trivial, fun R S _ _ _ _ f P => rfl⟩

end

end AuxNs4536.AuxNs1624
