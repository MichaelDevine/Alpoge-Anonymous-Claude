import Proofs.NumberField.NumberFieldMvpolyAlgHom18

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def aux_sym_6692 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem aux_eq_lem_2738 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : aux_sym_42 P U s = aux_sym_6692 h s :=
  dite_eq_left h

theorem le_of_ring_hom_lem_13 (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (schemeRingHomDef_27 f ≫ P) ⁻¹ᵁ U ∧ ∀ s, aux_sym_42 (schemeRingHomDef_27 f ≫ P) U s = f (aux_sym_42 P U s) := by
  have h' : ⊤ ≤ (schemeRingHomDef_27 f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (schemeRingHomDef_27 f x))
  refine ⟨h', fun s => ?_⟩
  rw [aux_sym_42, aux_sym_42, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (schemeRingHomDef_27 f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem aux_eq_lem_9008 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    schemeRingHomDef_27 (aux_sym_6692 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem le_of_ring_hom_lem_11 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (schemeRingHomDef_27 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, aux_sym_42 (schemeRingHomDef_27 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (schemeRingHomDef_27 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (aux_eq_lem_9008 hU h))
  rw [aux_eq_lem_2738 h]
  exact congrArg (fun f => f.hom s) this

theorem aux_eq_lem_656 (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, aux_sym_42 P U s = aux_sym_42 Q U s) : P = Q := by
  rw [← aux_eq_lem_9008 hU hP, ← aux_eq_lem_9008 hU hQ,
    show aux_sym_6692 hP = aux_sym_6692 hQ from RingHom.ext fun s => by
    rw [← aux_eq_lem_2738, ← aux_eq_lem_2738, e]]

theorem aux_iff_lem_2090 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (aux_sym_42 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, aux_sym_42, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace AuxNs6036

variable {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ} (c : A.AuxNs6103 m)

namespace AuxNs6103

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem aux_eq_lem_5878 (j : Fin m) : schemeRingHomDef_27 (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def ringHomDef_45 (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem aux_eq_lem_1266 (P : A.AuxStruct13 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (aux_sym_6692 h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = schemeRingHomDef_27 e := Over.w P
  rw [← aux_eq_lem_9008 (c.affine j) h, Category.assoc, ← aux_eq_lem_5878] at w
  simp only [schemeRingHomDef_27] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem eval_eq_of_mvpoly_lem_24 (P : A.AuxStruct13 e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    aux_sym_42 P.left _ (c.ringHomDef_45 j p) = p.eval₂ e fun i => aux_sym_42 P.left _ (c.ratio j i) := by
  simp only [aux_eq_lem_2738 h, ringHomDef_45, coe_eval₂Hom, eval₂_comp_left, aux_eq_lem_1266 P h]
  rfl

theorem aux_surjective_lem_11 (j : Fin m) : Function.Surjective (c.ringHomDef_45 j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.AuxStruct13 (c.const j) := Over.homMk (c.affine j).fromSpec (c.aux_eq_lem_5878 j).symm
  have key := le_of_ring_hom_lem_11 (c.affine j) (RingHom.id _)
  simp only [schemeRingHomDef_27, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem eq_of_scheme_lem_266 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : aux_sym_42 P _ (c.ratio j j) = 1 := by
  rw [c.aux_sym_6992, aux_eq_lem_2738 h, map_one]

theorem iff_of_scheme_lem_5 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (aux_sym_42 P _ (c.ratio j i)) := by
  rw [← aux_iff_lem_2090 h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem aux_eq_lem_8915 {P Q : A.AuxStruct13 e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (aux_sym_6589 : ∀ i, aux_sym_42 P.left _ (c.ratio j i) = aux_sym_42 Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (aux_eq_lem_656 (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.aux_surjective_lem_11 j s
  rw [eval_eq_of_mvpoly_lem_24 P hP, eval_eq_of_mvpoly_lem_24 Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext aux_sym_6589)

theorem aux_lem_593 (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.AuxStruct13 e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, aux_sym_42 P.left _ s = φ s := by
  refine ⟨Over.homMk (schemeRingHomDef_27 φ ≫ (c.affine j).fromSpec) ?_, le_of_ring_hom_lem_11 (c.affine j) φ⟩
  change (schemeRingHomDef_27 φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = schemeRingHomDef_27 e
  rw [Category.assoc, ← aux_eq_lem_5878, ← hφ]
  simp [schemeRingHomDef_27, Spec.map_comp]

end AuxNs6103

end AuxNs6036

end

end AuxNs4536
