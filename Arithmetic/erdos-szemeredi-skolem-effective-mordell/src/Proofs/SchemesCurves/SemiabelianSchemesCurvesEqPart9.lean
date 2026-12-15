import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace MatrixLinearNs112

variable {k : Type} [Field k]

lemma schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMap ψ ≫ specMap φ = specMap (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

def schemesCurvesDef_18 {X Y M : Over (Spec (.of k))} [MonObj M] (f : X ⟶ Y) : (Y ⟶ M) →* (X ⟶ M) where
  toFun g := f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := MonObj.comp_mul f

lemma witt_subspace_prop_lem_2 {K K' : Type} [Field K] [Field K'] (g : CommRingCat.of K ⟶ CommRingCat.of K')
    {X : Scheme.{0}} (u v : Spec (.of K) ⟶ X) (h : Spec.map g ≫ u = Spec.map g ≫ v) : u = v := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective u
  obtain ⟨⟨x', ψ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective v
  simp only [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp] at h ⊢
  have h' : (⟨x, φ ≫ g⟩ : Σ x, X.residueField x ⟶ CommRingCat.of K') = ⟨x', ψ ≫ g⟩ :=
    (X.SpecToEquivOfField K').symm.injective (by simpa using h)
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h'
  dsimp only at e he
  subst e
  have : φ = ψ := by
    ext t
    apply g.hom.injective
    simpa using congr_arg (fun q => q.hom t) he
  rw [this]

lemma mvpolyPolyDef_6 {K K' : Type} [Field K] [Field K'] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsPreimmersion j]
    (a : Spec (.of K) ⟶ X) (g : CommRingCat.of K ⟶ CommRingCat.of K') (h : Spec (.of K') ⟶ Y)
    (hh : Spec.map g ≫ a = h ≫ j) : ∃ b : Spec (.of K) ⟶ Y, b ≫ j = a := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hh ⊢
  obtain ⟨p⟩ : Nonempty (Spec (.of K')) := ⟨IsLocalRing.closedPoint K'⟩
  have hx : ∃ y, j y = x := ⟨h p, by
    have := congr_arg (fun f => f p) hh
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
    exact this.symm⟩
  obtain ⟨y, rfl⟩ := hx
  have hs : Surjective (j.residueFieldMap y) := by
    intro z
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨t, rfl⟩ := j.stalkMap_surjective y s
    exact ⟨X.residue _ t, congr_arg (fun q => q.hom t) (Scheme.residue_residueFieldMap j y)⟩
  have : IsIso (j.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap y).hom.injective, hs⟩
  refine ⟨Spec.map (inv (j.residueFieldMap y) ≫ φ) ≫ Y.fromSpecResidueField y, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]

def artinGaloisDef_30 (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (m : ℕ) :
    IntermediateField k Ω :=
  { ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω).eqLocusField (RingHom.id Ω) with
    algebraMap_mem' := fun c => (FiniteField.frobeniusAlgHom k Ω ^ m).commutes c }

lemma card_iff_lem_14 {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ} {x : Ω} :
    x ∈ artinGaloisDef_30 k Ω m ↔ x ^ (Fintype.card k ^ m) = x := by
  change (FiniteField.frobeniusAlgHom k Ω ^ m) x = x ↔ _
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma schemes_curves_mem_lem_126 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {N : ℕ} (hN : 2 ≤ N) {x : Ω}
    (hx : x ^ N = x) : x ∈ O := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  by_cases h0 : x = 0
  · rw [h0]; exact O.zero_mem
  have h1 : x * x ^ n = 1 := by
    apply mul_right_cancel₀ h0
    rw [← _root_.pow_succ', _root_.one_mul, ← _root_.pow_succ, hx]
  have h2 : x = x⁻¹ ^ n := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h1
  rw [h2]
  exact O.pow_mem h n

lemma schemes_curves_prop_of_card_lem {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (hm : 0 < m) {x : Ω} (hx : x ^ (Fintype.card k ^ m) = x) : IsAlgebraic k x :=
  ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Fintype.one_lt_card, by simp [hx]⟩

def core_arithmetic_prop_of_inj_lem {k R Ω : Type} [Field k] [CommRing R] [Field Ω] [Algebra k R] [Algebra k Ω]
    (O : ValuationSubring Ω) [Algebra k O] (hk : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c)
    (f : R →ₐ[k] Ω) (hf : ∀ y, f y ∈ O) : R →ₐ[k] O :=
  { f.toRingHom.codRestrict O hf with
    commutes' := fun c => Subtype.ext ((f.commutes c).trans (hk c).symm) }

end MatrixLinearNs112

theorem schemes_curves_eq_lem_3744 : ArtinGaloisNs2312 := by
  intro h_step_hyp_58680 k Ω _ _ _ _ B O hO
  let : Algebra k O := ((algebraMap k Ω).codRestrict O hO).toAlgebra
  have h_step_hyp_16402 : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c := fun _ => rfl
  have : IsScalarTower k O Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  let incl : O →ₐ[k] Ω := IsScalarTower.toAlgHom k O Ω
  let res : O →ₐ[k] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun _ => rfl }
  have hres : ∀ a b : O, res a = res b → (a : Ω) - b ∈ O.nonunits := fun a b h =>
    O.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, Ideal.Quotient.eq.mp h⟩
  have hb := h_step_hyp_58680 k O Ω B.toOver B.proper
  let E : (spec k O ⟶ B.toOver) ≃* (spec k Ω ⟶ B.toOver) :=
    MulEquiv.ofBijective (MatrixLinearNs112.schemesCurvesDef_18 (specMap incl)) hb
  let ρ := (MatrixLinearNs112.schemesCurvesDef_18 (specMap res)).comp E.symm.toMonoidHom
  have hρ : ∀ P, ρ P = specMap res ≫ E.symm P := fun _ => rfl
  have hE : ∀ P Q, E.symm P = Q ↔ P = specMap incl ≫ Q := fun P Q => E.symm_apply_eq
  refine ⟨ρ.ker, ?_, ?_⟩
  · intro σ τ Q hc
    have hQ : Q = specMap incl ≫ E.symm Q := (hE Q _).mp rfl
    have key : ∀ (σ' : Ω →ₐ[k] Ω) (h : ∀ y : O, σ'.comp incl y ∈ O),
        ρ (specMap σ' ≫ Q) = specMap (res.comp (MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 (σ'.comp incl) h)) ≫
          E.symm Q := by
      intro σ' h
      have h0 : σ'.comp incl = incl.comp (MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 (σ'.comp incl) h) :=
        AlgHom.ext fun _ => rfl
      have h1 : E.symm (specMap σ' ≫ Q) =
          specMap (MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 (σ'.comp incl) h) ≫ E.symm Q := by
        rw [hE]
        conv_lhs => rw [hQ]
        rw [← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962, ← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962]
        exact congr_arg (fun a => specMap a ≫ E.symm Q) h0
      rw [hρ, h1, ← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962]
    have h2 : res.comp (MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 (σ.comp incl) fun y => (hc y y.2).1) =
        res.comp (MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 (τ.comp incl) fun y => (hc y y.2).2.1) := by
      ext y
      apply Ideal.Quotient.eq.mpr
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hc y y.2).2.2
      exact hm
    rw [MonoidHom.mem_ker, map_div, key σ (fun y => (hc y y.2).1), key τ (fun y => (hc y y.2).2.1),
      h2, div_self']
  · intro m c hm hc
    have hq : 2 ≤ Fintype.card k ^ m :=
      (Fintype.one_lt_card (α := k)).trans_le (Nat.le_self_pow (by omega) _)
    let L := MatrixLinearNs112.artinGaloisDef_30 k Ω m
    have h_step_hyp_52242 : ∀ x : L, algebraMap L Ω x ∈ O := fun x =>
      MatrixLinearNs112.schemes_curves_mem_lem_126 O hq (MatrixLinearNs112.card_iff_lem_14.mp x.2)
    let h_step_hyp_54018 : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
    let combinatoricsGraphDef_230 : L →ₐ[k] O := MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 h_step_hyp_54018 h_step_hyp_52242
    obtain ⟨⟨x, φ⟩, hx⟩ := (B.toOver.left.SpecToEquivOfField Ω).symm.surjective c.left
    simp only [Scheme.SpecToEquivOfField_symm_apply] at hx
    have hφ : ∀ t, φ t ∈ L := by
      have h1 : (Spec.map (CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)) ≫ Spec.map φ) ≫
            B.toOver.left.fromSpecResidueField x =
          Spec.map φ ≫ B.toOver.left.fromSpecResidueField x := by
        rw [Category.assoc, hx]
        exact congr_arg (fun f => f.left) hc
      rw [← Spec.map_comp] at h1
      have h2 : (⟨x, φ ≫ CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)⟩ :
            Σ x, B.toOver.left.residueField x ⟶ CommRingCat.of Ω) = ⟨x, φ⟩ :=
        (B.toOver.left.SpecToEquivOfField Ω).symm.injective h1
      obtain ⟨_, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h2
      intro t
      have h3 := congr_arg (fun q => q.hom t) he
      simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
      exact h3
    let h_step_hyp_54546 : B.toOver.left.residueField x ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (φ.hom.codRestrict L hφ)
    have h_mvpoly_poly_hyp_50 : h_step_hyp_54546 ≫ CommRingCat.ofHom h_step_hyp_54018.toRingHom = φ := by ext t; rfl
    let h_step_hyp_50550 : Spec (.of L) ⟶ B.toOver.left := Spec.map h_step_hyp_54546 ≫ B.toOver.left.fromSpecResidueField x
    have h_step_hyp_40126 : Spec.map (CommRingCat.ofHom h_step_hyp_54018.toRingHom) ≫ h_step_hyp_50550 = c.left := by
      rw [← hx, ← Category.assoc, ← Spec.map_comp, h_mvpoly_poly_hyp_50]
    have val_fld_1804 : h_step_hyp_50550 ≫ B.toOver.hom = (spec k L).hom := by
      apply MatrixLinearNs112.witt_subspace_prop_lem_2 (CommRingCat.ofHom h_step_hyp_54018.toRingHom)
      rw [← Category.assoc, h_step_hyp_40126, Over.w c]
      change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom
        h_step_hyp_54018.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
      rw [← Spec.map_comp]
      rfl
    let artinGaloisDef_1328 : spec k L ⟶ B.toOver := Over.homMk h_step_hyp_50550 val_fld_1804
    have prop_fld_2202 : specMap h_step_hyp_54018 ≫ artinGaloisDef_1328 = c := Over.OverMorphism.ext h_step_hyp_40126
    have h_closed_hyp_24 : E.symm c = specMap combinatoricsGraphDef_230 ≫ artinGaloisDef_1328 := by
      rw [hE]
      conv_lhs => rw [← prop_fld_2202]
      rw [← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962]
      rfl
    have h_mem_hyp_3336 : ρ c = specMap (res.comp combinatoricsGraphDef_230) ≫ artinGaloisDef_1328 := by
      rw [hρ, h_closed_hyp_24, ← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962]
    refine ⟨fun h_le_hyp_2026 => ?_, fun R _ _ j f hj hf hN => ?_⟩
    · rw [MonoidHom.mem_ker, h_mem_hyp_3336] at h_le_hyp_2026
      have h1 : artinGaloisDef_1328 = 1 := by
        apply Over.OverMorphism.ext
        apply MatrixLinearNs112.witt_subspace_prop_lem_2 (CommRingCat.ofHom (res.comp combinatoricsGraphDef_230).toRingHom)
        exact congr_arg (fun f => f.left) (h_le_hyp_2026.trans (MonObj.comp_one (specMap (res.comp combinatoricsGraphDef_230))).symm)
      rw [← prop_fld_2202, h1, MonObj.comp_one]
    · have hj' : IsPreimmersion j.left := hj.toIsPreimmersion
      let mvpolyPolyInjDef_2 : R →ₐ[k] O := MatrixLinearNs112.core_arithmetic_prop_of_inj_lem O h_step_hyp_16402 f hf
      have h_step_hyp_12922 : E.symm (specMap f ≫ j) = specMap mvpolyPolyInjDef_2 ≫ j := by
        rw [hE, ← Category.assoc, MatrixLinearNs112.schemes_curves_eq_lem_1962]
        rfl
      rw [MonoidHom.mem_ker, map_div, div_eq_one, h_mem_hyp_3336, hρ, h_step_hyp_12922, ← Category.assoc,
        MatrixLinearNs112.schemes_curves_eq_lem_1962] at hN
      have hN' := congr_arg (fun f => f.left) hN
      simp only [Over.comp_left] at hN'
      obtain ⟨b, hb⟩ := MatrixLinearNs112.mvpolyPolyDef_6 j.left h_step_hyp_50550 (CommRingCat.ofHom (res.comp combinatoricsGraphDef_230).toRingHom)
        (Spec.map (CommRingCat.ofHom (res.comp mvpolyPolyInjDef_2).toRingHom)) hN'.symm
      obtain ⟨h, rfl⟩ := Spec.map_surjective b
      have hk : CommRingCat.ofHom (algebraMap k R) ≫ h = CommRingCat.ofHom (algebraMap k L) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have h1 : j.left ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w j
        rw [← h1, ← Category.assoc, hb]
        exact val_fld_1804
      let contDef_50 : R →ₐ[k] L := { h.hom with commutes' := fun c => congr_arg (fun q => q.hom c) hk }
      have h_ideal_mem_hyp_64 : specMap contDef_50 ≫ j = artinGaloisDef_1328 := Over.OverMorphism.ext hb
      refine ⟨h_step_hyp_54018.comp contDef_50, ?_, fun y => ⟨?_, ?_⟩⟩
      · rw [← MatrixLinearNs112.schemes_curves_eq_lem_1962, Category.assoc, h_ideal_mem_hyp_64, prop_fld_2202]
      · exact MatrixLinearNs112.schemes_curves_prop_of_card_lem hm (MatrixLinearNs112.card_iff_lem_14.mp (contDef_50 y).2)
      · have h2 : Spec.map (CommRingCat.ofHom (res.comp mvpolyPolyInjDef_2).toRingHom) =
            Spec.map (h ≫ CommRingCat.ofHom (res.comp combinatoricsGraphDef_230).toRingHom) := by
          rw [Spec.map_comp]
          apply (cancel_mono j.left).mp
          rw [Category.assoc, hb]
          exact hN'
        exact hres (mvpolyPolyInjDef_2 y) (combinatoricsGraphDef_230 (contDef_50 y)) (congr_arg (fun q => q.hom y) (Spec.map_injective h2))

end Arithmetic2.AbelianHeights.Semiabelian
