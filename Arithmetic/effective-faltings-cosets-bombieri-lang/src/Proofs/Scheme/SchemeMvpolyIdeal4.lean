import Proofs.Scheme.SchemeMvpolySubmodule4
import Proofs.Scheme.SchemeMvpolyIdeal5

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294 Limits

noncomputable section

namespace AuxNs1436

variable {K : aux_decl_563} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : AuxNs1624 K}
  {T : AuxNs3260 ρ}

section Ideal

variable {R S A L : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing A] [Algebra K A]
  [Field L] [Algebra K L]

def idealDef_17 (P : T.aux_sym_3628 R) (j : Fin (r + 1)) : Ideal R := (T.isOpen P j).choose

theorem iff_of_alg_hom_lem_2 (P : T.aux_sym_3628 R) (j : Fin (r + 1)) (f : R →ₐ[K] S) :
    (∃ y, T.aux_sym_6738 (T.map f P) j y) ↔ (idealDef_17 P j).map f = ⊤ :=
  (T.isOpen P j).choose_spec S f

theorem aux_iff_lem_527 (P : T.aux_sym_3628 R) (j : Fin (r + 1)) : (∃ y, T.aux_sym_6738 P j y) ↔ idealDef_17 P j = ⊤ := by
  have h := iff_of_alg_hom_lem_2 P j (AlgHom.id K R)
  have e : (idealDef_17 P j).map (AlgHom.id K R) = idealDef_17 P j :=
    le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => hx) fun x hx => Ideal.mem_map_of_mem _ hx
  rwa [T.map_id, e] at h

theorem ring_hom_iff_of_ideal_alg_hom_lem (φ : R →ₐ[K] L) (I : Ideal R) : I.map φ = ⊤ ↔ ¬ I ≤ RingHom.ker φ := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  rcases (I.map φ).eq_bot_or_top with h | h <;> simp [h]

theorem aux_lem_27436 (w : Ideal A) [w.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (φ : A →ₐ[K] L), RingHom.ker φ = w := by
  letI : Algebra K w.ResidueField := ((algebraMap A w.ResidueField).comp (algebraMap K A)).toAlgebra
  exact ⟨w.ResidueField, inferInstance, inferInstance,
    { algebraMap A w.ResidueField with commutes' := fun _ => rfl }, Ideal.ker_algebraMap_residueField w⟩

theorem comap_iff_of_ideal_alg_hom_lem {P : T.aux_sym_3628 R} {Q : T.aux_sym_3628 S} (g : R →ₐ[K] A) (h : S →ₐ[K] A)
    (e : T.map g P = T.map h Q) (j : Fin (r + 1)) (w : Ideal A) [w.IsPrime] :
    ¬ idealDef_17 P j ≤ w.comap g ↔ ¬ idealDef_17 Q j ≤ w.comap h := by
  obtain ⟨L, _, _, φ, hφ⟩ := aux_lem_27436 (K := K) w
  have k : ∀ {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A), RingHom.ker (φ.comp f) = w.comap f := by
    intro B _ _ f
    ext x
    simp [RingHom.mem_ker, ← hφ]
  rw [← k, ← k, ← ring_hom_iff_of_ideal_alg_hom_lem, ← ring_hom_iff_of_ideal_alg_hom_lem, ← iff_of_alg_hom_lem_2, ← iff_of_alg_hom_lem_2,
    ← T.map_map, ← T.map_map, e]

end Ideal

theorem aux_lem_15802 {Z : Scheme} (z : Z) :
    ∃ (V : Z.Opens) (hV : IsAffineOpen V) (w : Spec Γ(Z, V)), hV.fromSpec w = z := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.1 Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have : z ∈ Set.range hV'.fromSpec := by
    rw [hV'.range_fromSpec]
    exact hz
  obtain ⟨w, hw⟩ := this
  exact ⟨V, hV', w, hw⟩

theorem scheme_eq_of_ring_hom_lem_12 {k : Type} [CommRing k] {A : CommRingCat} {R S : Type} [CommRing R] [CommRing S]
    (a : Spec A ⟶ Spec (.of R)) (b : Spec A ⟶ Spec (.of S)) (f : k →+* R) (f' : k →+* S)
    (h : a ≫ schemeRingHomDef_27 f = b ≫ schemeRingHomDef_27 f') : (Spec.preimage a).hom.comp f = (Spec.preimage b).hom.comp f' := by
  rw [← Spec.map_preimage a, ← Spec.map_preimage b, schemeRingHomDef_27, schemeRingHomDef_27, ← Spec.map_comp, ← Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X))

theorem alg_hom_comap_eq_of_scheme_lem (hψ : AuxNs5742 T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] (P : T.aux_sym_3628 R) (Q : T.aux_sym_3628 S) {Z : Scheme} (f₁ : Z ⟶ Spec (.of R)) (f₂ : Z ⟶ Spec (.of S))
    (hf : f₁ ≫ (ψ R P).toMul.left = f₂ ≫ (ψ S Q).toMul.left) (z : Z) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = (f₁ z).asIdeal ∧ w.asIdeal.comap h = (f₂ z).asIdeal := by
  obtain ⟨V, hV, w, hw⟩ := aux_lem_15802 z
  letI : Algebra K Γ(Z, V) := ((Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R)).toAlgebra
  have hab : (hV.fromSpec ≫ f₁) ≫ (ψ R P).toMul.left = (hV.fromSpec ≫ f₂) ≫ (ψ S Q).toMul.left := by
    rw [Category.assoc, Category.assoc, hf]
  have hc : (Spec.preimage (hV.fromSpec ≫ f₂)).hom.comp (algebraMap K S) =
      (Spec.preimage (hV.fromSpec ≫ f₁)).hom.comp (algebraMap K R) := by
    refine (scheme_eq_of_ring_hom_lem_12 _ _ _ _ ?_).symm
    have e₁ := Over.w (ψ R P).toMul
    have e₂ := Over.w (ψ S Q).toMul
    simp only [Over.mk_hom] at e₁ e₂
    rw [← e₁, ← e₂, ← Category.assoc, hab, Category.assoc]
  let g : R →ₐ[K] Γ(Z, V) := { (Spec.preimage (hV.fromSpec ≫ f₁)).hom with commutes' := fun _ => rfl }
  let h : S →ₐ[K] Γ(Z, V) :=
    { (Spec.preimage (hV.fromSpec ≫ f₂)).hom with commutes' := fun x => congrArg (· x) hc }
  have ga : schemeRingHomDef_27 (g : R →+* Γ(Z, V)) = hV.fromSpec ≫ f₁ := Spec.map_preimage _
  have hb : schemeRingHomDef_27 (h : S →+* Γ(Z, V)) = hV.fromSpec ≫ f₂ := Spec.map_preimage _
  refine ⟨Γ(Z, V), inferInstance, inferInstance, g, h, w, aux_eq_lem_4812 (ψ := ψ) ?_, ?_, ?_⟩
  · rw [hψ, hψ, ga, hb, hab]
  · have e : (hV.fromSpec ≫ f₁) w = f₁ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← ga] at e
    exact congrArg PrimeSpectrum.asIdeal e
  · have e : (hV.fromSpec ≫ f₂) w = f₂ z := by rw [Scheme.Hom.comp_apply, hw]
    rw [← hb] at e
    exact congrArg PrimeSpectrum.asIdeal e

theorem aux_lem_6477 (hψ : AuxNs5742 T ψ) {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (P : T.aux_sym_3628 R) (Q : T.aux_sym_3628 S) (p : Spec (.of R)) (q : Spec (.of S))
    (hpq : (ψ R P).toMul.left p = (ψ S Q).toMul.left q) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (g : R →ₐ[K] A) (h : S →ₐ[K] A) (w : PrimeSpectrum A),
      T.map g P = T.map h Q ∧ w.asIdeal.comap g = p.asIdeal ∧ w.asIdeal.comap h = q.asIdeal := by
  obtain ⟨z, aux_sym_10234, hz2⟩ := Scheme.Pullback.exists_preimage_pullback p q hpq
  have := alg_hom_comap_eq_of_scheme_lem ψ hψ P Q _ _ pullback.condition z
  rwa [aux_sym_10234, hz2] at this

def schemeDef_132 (j : Fin (r + 1)) : Set G.X.left :=
  {x | ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (P : T.aux_sym_3628 R) (p : Spec (.of R)),
    (ψ R P).toMul.left p = x ∧ ¬ idealDef_17 P j ≤ p.asIdeal}

variable {ψ}

theorem iff_of_scheme_lem_9 (hψ : AuxNs5742 T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.aux_sym_3628 R) (j : Fin (r + 1))
    (p : Spec (.of R)) : (ψ R P).toMul.left p ∈ schemeDef_132 ψ j ↔ ¬ idealDef_17 P j ≤ p.asIdeal := by
  refine ⟨fun ⟨S, _, _, Q, q, hq, hQ⟩ => ?_, fun h => ⟨R, _, _, P, p, rfl, h⟩⟩
  obtain ⟨A, _, _, g, h, w, e, hg, hh⟩ := aux_lem_6477 ψ hψ Q P q p hq
  rw [← hg] at hQ
  rw [← hh]
  exact (comap_iff_of_ideal_alg_hom_lem g h e j w.asIdeal).1 hQ

def auxDef_6660 {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K R)) : T.aux_sym_3628 R :=
  (ψ R).symm (.ofMul (Over.homMk P hP))

theorem eq_of_scheme_alg_hom_lem_2 {R : Type} [CommRing R] [Algebra K R] (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K R)) : (ψ R (auxDef_6660 (ψ := ψ) P hP)).toMul.left = P := by
  simp [auxDef_6660]

abbrev schemeDef_171 {A : CommRingCat} (P : Spec A ⟶ G.X.left) : Algebra K A :=
  (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra

theorem of_scheme_lem_42 {A : CommRingCat} (P : Spec A ⟶ G.X.left) :
    letI := schemeDef_171 P
    P ≫ G.X.hom = schemeRingHomDef_27 (algebraMap K A) :=
  (Spec.map_preimage _).symm

theorem aux_lem_15034 (hψ : AuxNs5742 T ψ) (j : Fin (r + 1)) : IsOpen (schemeDef_132 (G := G) ψ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨V, hV, w, rfl⟩ := aux_lem_15802 x
  letI := schemeDef_171 hV.fromSpec
  set P : T.aux_sym_3628 Γ(G.X.left, V) := auxDef_6660 hV.fromSpec (of_scheme_lem_42 hV.fromSpec)
  have hP : (ψ _ P).toMul.left = hV.fromSpec := eq_of_scheme_alg_hom_lem_2 _ _
  refine ⟨hV.fromSpec '' (PrimeSpectrum.zeroLocus (idealDef_17 P j : Set Γ(G.X.left, V)))ᶜ, ?_,
    hV.fromSpec.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hP]
    exact (iff_of_scheme_lem_9 hψ P j q).2 hq
  · refine ⟨w, ?_, rfl⟩
    rw [← hP] at hx
    exact (iff_of_scheme_lem_9 hψ P j w).1 hx

def auxDef_12275 (hψ : AuxNs5742 T ψ) (j : Fin (r + 1)) : G.X.left.Opens := ⟨schemeDef_132 ψ j, aux_lem_15034 hψ j⟩

theorem aux_iff_lem_2100 (hψ : AuxNs5742 T ψ) {R : Type} [CommRing R] [Algebra K R] (P : T.aux_sym_3628 R)
    (j : Fin (r + 1)) : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ auxDef_12275 hψ j ↔ ∃ y, T.aux_sym_6738 P j y := by
  rw [aux_iff_lem_527]
  constructor
  · intro h
    by_contra aux_sym_8036
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    exact (iff_of_scheme_lem_9 hψ P j ⟨M, hM.isPrime⟩).1 (h (show (⟨M, hM.isPrime⟩ : Spec (.of R)) ∈ ⊤ from trivial)) hle
  · intro h p _
    exact (iff_of_scheme_lem_9 hψ P j p).2 fun hle => p.2.ne_top (top_le_iff.1 (h ▸ hle))

end AuxNs1436

end

end AuxNs4536.AuxNs1624
