import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs353

variable {k : Type} [Field k]

lemma aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    schemeRingHomDef_27 ψ ≫ schemeRingHomDef_27 φ = schemeRingHomDef_27 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [schemeRingHomDef_27, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

def schemeDef_2 {X Y M : Over (Spec (.of k))} [MonObj M] (f : X ⟶ Y) : (Y ⟶ M) →* (X ⟶ M) where
  toFun g := f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := MonObj.comp_mul f

lemma aux_lem_114 {K K' : Type} [Field K] [Field K'] (g : CommRingCat.of K ⟶ CommRingCat.of K')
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

lemma aux_sym_37 {K K' : Type} [Field K] [Field K'] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsPreimmersion j]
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

def intermediateFieldAlgHomDef (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (m : ℕ) :
    IntermediateField k Ω :=
  { ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω).eqLocusField (RingHom.id Ω) with
    algebraMap_mem' := fun c => (FiniteField.frobeniusAlgHom k Ω ^ m).commutes c }

lemma card_iff_lem {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ} {x : Ω} :
    x ∈ intermediateFieldAlgHomDef k Ω m ↔ x ^ (Fintype.card k ^ m) = x := by
  change (FiniteField.frobeniusAlgHom k Ω ^ m) x = x ↔ _
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma aux_mem_lem_658 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {N : ℕ} (hN : 2 ≤ N) {x : Ω}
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

lemma of_card_lem_5 {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (hm : 0 < m) {x : Ω} (hx : x ^ (Fintype.card k ^ m) = x) : IsAlgebraic k x :=
  ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Fintype.one_lt_card, by simp [hx]⟩

def aux_decl_105 {k R Ω : Type} [Field k] [CommRing R] [Field Ω] [Algebra k R] [Algebra k Ω]
    (O : ValuationSubring Ω) [Algebra k O] (hk : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c)
    (f : R →ₐ[k] Ω) (hf : ∀ y, f y ∈ O) : R →ₐ[k] O :=
  { f.toRingHom.codRestrict O hf with
    commutes' := fun c => Subtype.ext ((f.commutes c).trans (hk c).symm) }

end AuxNs353

theorem aux_lem_30533 : AuxNs5061 := by
  intro h_step_51950 k Ω _ _ _ _ B O hO
  let : Algebra k O := ((algebraMap k Ω).codRestrict O hO).toAlgebra
  have h_step_14438 : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c := fun _ => rfl
  have : IsScalarTower k O Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  let incl : O →ₐ[k] Ω := IsScalarTower.toAlgHom k O Ω
  let res : O →ₐ[k] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun _ => rfl }
  have hres : ∀ a b : O, res a = res b → (a : Ω) - b ∈ O.nonunits := fun a b h =>
    O.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, Ideal.Quotient.eq.mp h⟩
  have hb := h_step_51950 k O Ω B.toOver B.proper
  let E : (spec k O ⟶ B.toOver) ≃* (spec k Ω ⟶ B.toOver) :=
    MulEquiv.ofBijective (AuxNs353.schemeDef_2 (schemeRingHomDef_27 incl)) hb
  let ρ := (AuxNs353.schemeDef_2 (schemeRingHomDef_27 res)).comp E.symm.toMonoidHom
  have hρ : ∀ P, ρ P = schemeRingHomDef_27 res ≫ E.symm P := fun _ => rfl
  have hE : ∀ P Q, E.symm P = Q ↔ P = schemeRingHomDef_27 incl ≫ Q := fun P Q => E.symm_apply_eq
  refine ⟨ρ.ker, ?_, ?_⟩
  · intro σ τ Q hc
    have hQ : Q = schemeRingHomDef_27 incl ≫ E.symm Q := (hE Q _).mp rfl
    have key : ∀ (σ' : Ω →ₐ[k] Ω) (h : ∀ y : O, σ'.comp incl y ∈ O),
        ρ (schemeRingHomDef_27 σ' ≫ Q) = schemeRingHomDef_27 (res.comp (AuxNs353.aux_decl_105 O h_step_14438 (σ'.comp incl) h)) ≫
          E.symm Q := by
      intro σ' h
      have h0 : σ'.comp incl = incl.comp (AuxNs353.aux_decl_105 O h_step_14438 (σ'.comp incl) h) :=
        AlgHom.ext fun _ => rfl
      have h1 : E.symm (schemeRingHomDef_27 σ' ≫ Q) =
          schemeRingHomDef_27 (AuxNs353.aux_decl_105 O h_step_14438 (σ'.comp incl) h) ≫ E.symm Q := by
        rw [hE]
        conv_lhs => rw [hQ]
        rw [← Category.assoc, AuxNs353.aux_eq_lem_7905, ← Category.assoc, AuxNs353.aux_eq_lem_7905]
        exact congr_arg (fun a => schemeRingHomDef_27 a ≫ E.symm Q) h0
      rw [hρ, h1, ← Category.assoc, AuxNs353.aux_eq_lem_7905]
    have h2 : res.comp (AuxNs353.aux_decl_105 O h_step_14438 (σ.comp incl) fun y => (hc y y.2).1) =
        res.comp (AuxNs353.aux_decl_105 O h_step_14438 (τ.comp incl) fun y => (hc y y.2).2.1) := by
      ext y
      apply Ideal.Quotient.eq.mpr
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hc y y.2).2.2
      exact hm
    rw [MonoidHom.mem_ker, map_div, key σ (fun y => (hc y y.2).1), key τ (fun y => (hc y y.2).2.1),
      h2, div_self']
  · intro m c hm hc
    have hq : 2 ≤ Fintype.card k ^ m :=
      (Fintype.one_lt_card (α := k)).trans_le (Nat.le_self_pow (by omega) _)
    let L := AuxNs353.intermediateFieldAlgHomDef k Ω m
    have h_step_46242 : ∀ x : L, algebraMap L Ω x ∈ O := fun x =>
      AuxNs353.aux_mem_lem_658 O hq (AuxNs353.card_iff_lem.mp x.2)
    let h_step_47805 : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
    let aux_sym_3518 : L →ₐ[k] O := AuxNs353.aux_decl_105 O h_step_14438 h_step_47805 h_step_46242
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
    let h_step_48308 : B.toOver.left.residueField x ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (φ.hom.codRestrict L hφ)
    have h_step_18507 : h_step_48308 ≫ CommRingCat.ofHom h_step_47805.toRingHom = φ := by ext t; rfl
    let h_step_44745 : Spec (.of L) ⟶ B.toOver.left := Spec.map h_step_48308 ≫ B.toOver.left.fromSpecResidueField x
    have h_step_35407 : Spec.map (CommRingCat.ofHom h_step_47805.toRingHom) ≫ h_step_44745 = c.left := by
      rw [← hx, ← Category.assoc, ← Spec.map_comp, h_step_18507]
    have aux_sym_3171 : h_step_44745 ≫ B.toOver.hom = (spec k L).hom := by
      apply AuxNs353.aux_lem_114 (CommRingCat.ofHom h_step_47805.toRingHom)
      rw [← Category.assoc, h_step_35407, Over.w c]
      change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom
        h_step_47805.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
      rw [← Spec.map_comp]
      rfl
    let aux_sym_9065 : spec k L ⟶ B.toOver := Over.homMk h_step_44745 aux_sym_3171
    have aux_sym_10160 : schemeRingHomDef_27 h_step_47805 ≫ aux_sym_9065 = c := Over.OverMorphism.ext h_step_35407
    have h_step_7328 : E.symm c = schemeRingHomDef_27 aux_sym_3518 ≫ aux_sym_9065 := by
      rw [hE]
      conv_lhs => rw [← aux_sym_10160]
      rw [← Category.assoc, AuxNs353.aux_eq_lem_7905]
      rfl
    have h_step_43467 : ρ c = schemeRingHomDef_27 (res.comp aux_sym_3518) ≫ aux_sym_9065 := by
      rw [hρ, h_step_7328, ← Category.assoc, AuxNs353.aux_eq_lem_7905]
    refine ⟨fun h_step_7475 => ?_, fun R _ _ j f hj hf hN => ?_⟩
    · rw [MonoidHom.mem_ker, h_step_43467] at h_step_7475
      have h1 : aux_sym_9065 = 1 := by
        apply Over.OverMorphism.ext
        apply AuxNs353.aux_lem_114 (CommRingCat.ofHom (res.comp aux_sym_3518).toRingHom)
        exact congr_arg (fun f => f.left) (h_step_7475.trans (MonObj.comp_one (schemeRingHomDef_27 (res.comp aux_sym_3518))).symm)
      rw [← aux_sym_10160, h1, MonObj.comp_one]
    · have hj' : IsPreimmersion j.left := hj.toIsPreimmersion
      let aux_sym_2492 : R →ₐ[k] O := AuxNs353.aux_decl_105 O h_step_14438 f hf
      have h_step_11403 : E.symm (schemeRingHomDef_27 f ≫ j) = schemeRingHomDef_27 aux_sym_2492 ≫ j := by
        rw [hE, ← Category.assoc, AuxNs353.aux_eq_lem_7905]
        rfl
      rw [MonoidHom.mem_ker, map_div, div_eq_one, h_step_43467, hρ, h_step_11403, ← Category.assoc,
        AuxNs353.aux_eq_lem_7905] at hN
      have hN' := congr_arg (fun f => f.left) hN
      simp only [Over.comp_left] at hN'
      obtain ⟨b, hb⟩ := AuxNs353.aux_sym_37 j.left h_step_44745 (CommRingCat.ofHom (res.comp aux_sym_3518).toRingHom)
        (Spec.map (CommRingCat.ofHom (res.comp aux_sym_2492).toRingHom)) hN'.symm
      obtain ⟨h, rfl⟩ := Spec.map_surjective b
      have hk : CommRingCat.ofHom (algebraMap k R) ≫ h = CommRingCat.ofHom (algebraMap k L) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have h1 : j.left ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w j
        rw [← h1, ← Category.assoc, hb]
        exact aux_sym_3171
      let aux_sym_8722 : R →ₐ[k] L := { h.hom with commutes' := fun c => congr_arg (fun q => q.hom c) hk }
      have h_step_54951 : schemeRingHomDef_27 aux_sym_8722 ≫ j = aux_sym_9065 := Over.OverMorphism.ext hb
      refine ⟨h_step_47805.comp aux_sym_8722, ?_, fun y => ⟨?_, ?_⟩⟩
      · rw [← AuxNs353.aux_eq_lem_7905, Category.assoc, h_step_54951, aux_sym_10160]
      · exact AuxNs353.of_card_lem_5 hm (AuxNs353.card_iff_lem.mp (aux_sym_8722 y).2)
      · have h2 : Spec.map (CommRingCat.ofHom (res.comp aux_sym_2492).toRingHom) =
            Spec.map (h ≫ CommRingCat.ofHom (res.comp aux_sym_3518).toRingHom) := by
          rw [Spec.map_comp]
          apply (cancel_mono j.left).mp
          rw [Category.assoc, hb]
          exact hN'
        exact hres (aux_sym_2492 y) (aux_sym_3518 (aux_sym_8722 y)) (congr_arg (fun q => q.hom y) (Spec.map_injective h2))

end aux_sym_5167.aux_sym_6953.aux_sym_8254
