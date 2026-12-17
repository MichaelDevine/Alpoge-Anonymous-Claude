import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs1901

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def AuxNs4866 (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def aux_sym_362 {R : Subalgebra O K} {S : Subalgebra F K} (h : AuxNs4866 R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem of_subalgebra_lem_3 {R : Subalgebra O K} {S : Subalgebra F K} (h : AuxNs4866 R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (aux_sym_362 h).toAlgebra := by
  let _ : Algebra R S := (aux_sym_362 h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem aux_sym_8097 {R : Subalgebra O K} {S : Subalgebra F K} (h : AuxNs4866 R S) :
    @IsScalarTower R S K (aux_sym_362 h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (aux_sym_362 h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem alg_hom_of_subalgebra_lem {R : Subalgebra O K} {S : Subalgebra F K} (h : AuxNs4866 R S) :
    IsPullback (spec (aux_sym_362 h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (aux_sym_362 h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := of_subalgebra_lem_3 h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem aux_lem_22317 (ψ : K) : AuxNs4866 (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem aux_lem_88 {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ aux_sym_354 R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [aux_sym_354, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem aux_lem_1823 (ψ : K) : AuxNs4866 (aux_sym_354 O ψ) (aux_sym_354 F ψ) := by
  have hs := aux_lem_22317 (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (aux_sym_362 hs).toAlgebra
  have := aux_sym_8097 hs
  have := of_subalgebra_lem_3 hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [aux_lem_88] at hx
    change x ∈ aux_sym_354 F ψ
    rw [aux_lem_88]
    exact hx.tower_top
  · rw [aux_lem_88] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [aux_lem_88, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem aux_lem_30025 (hA : auxDef_11) (φ : K) (hφ : φ ≠ 0) :
    AuxNs4866 (aux_sym_354 O φ ⊔ aux_sym_354 O φ⁻¹) (aux_sym_354 F φ ⊔ aux_sym_354 F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := aux_lem_1823 (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem aux_eq_lem_10155 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem alg_hom_subalgebra_eq_lem_2 {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [aux_eq_lem_10155]; rfl

theorem alg_hom_subalgebra_eq_lem {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [aux_eq_lem_10155]; rfl

theorem subalgebra_lem_2 {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : AuxNs4866 R₁ S₁)
    (hW : AuxNs4866 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (aux_sym_362 h₁) =
      spec (aux_sym_362 hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [aux_eq_lem_10155, aux_eq_lem_10155]; rfl

theorem subalgebra_lem {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : AuxNs4866 R₂ S₂)
    (hW : AuxNs4866 (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (aux_sym_362 h₂) =
      spec (aux_sym_362 hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [aux_eq_lem_10155, aux_eq_lem_10155]; rfl

theorem aux_sym_7565 {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : AuxNs4866 R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (aux_sym_362 h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := alg_hom_of_subalgebra_lem h
  refine ⟨pullback.lift (spec (aux_sym_362 h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem aux_decl_21 (hA : auxDef_11) (φ : K) (G : AuxNs6868 O φ) (hφ : φ ≠ 0) :
    ∃ (G' : AuxNs6868 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have aux_sym_10768 := aux_lem_1823 (O := O) φ
  have aux_sym_1795 := aux_lem_1823 (O := O) φ⁻¹
  have aux_sym_8799 := aux_lem_30025 (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := aux_sym_7565 G.t aux_sym_10768 G.a G.aux_sym_4442
  obtain ⟨b', hb, hb'⟩ := aux_sym_7565 G.t aux_sym_1795 G.b G.alg_hom_fld_32
  have aux_sym_5994 := alg_hom_of_subalgebra_lem aux_sym_8799
  have h_step_15955 := IsPullback.of_right (h₁₂ := spec (algebraMap F (aux_sym_354 F φ)))
    (h₂₂ := spec (algebraMap O (aux_sym_354 O φ)))
    (by rw [alg_hom_subalgebra_eq_lem_2, alg_hom_subalgebra_eq_lem_2]; exact aux_sym_5994.flip) (subalgebra_lem_2 aux_sym_10768 aux_sym_8799) (alg_hom_of_subalgebra_lem aux_sym_10768).flip
  have aux_sym_8728 := h_step_15955.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := aux_sym_354 F φ) (b := aux_sym_354 F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := aux_sym_354 F φ) (b := aux_sym_354 F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        subalgebra_lem_2 aux_sym_10768 aux_sym_8799, subalgebra_lem aux_sym_1795 aux_sym_8799, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', alg_hom_subalgebra_eq_lem_2, alg_hom_subalgebra_eq_lem]
  have top := IsPullback.of_right (h₁₂ := spec (aux_sym_362 aux_sym_1795)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [subalgebra_lem aux_sym_1795 aux_sym_8799, ha.w]; exact aux_sym_8728.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.scheme_fld_17,
    MorphismProperty.of_isPullback hb.flip G.scheme_fld_15,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end AuxNs1901

theorem aux_lem_21156 : auxDef_3258 := by
  intro hA F K _ _ _ O φ G hφ
  exact AuxNs1901.aux_decl_21 hA φ G hφ

end aux_sym_5167.AuxNs2369
