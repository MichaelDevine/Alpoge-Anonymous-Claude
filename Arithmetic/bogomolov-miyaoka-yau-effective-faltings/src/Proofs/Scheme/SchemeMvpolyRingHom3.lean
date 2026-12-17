import Proofs.Scheme.SchemeMvpolyIdeal5
import Proofs.Scheme.SchemeIdealRingHomIff
import Proofs.MvPolynomial.MvpolySubmoduleLocalizationEqZero

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial AuxNs3019.AuxNs3294

noncomputable section

namespace AuxNs6036

variable {K : aux_decl_563} (A : AuxNs6036 K)

instance h_step_14200 : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def schemeDef_53 (f : R →ₐ[K] S) :
    Over.mk (schemeRingHomDef_27 (algebraMap K S)) ⟶ Over.mk (schemeRingHomDef_27 (algebraMap K R)) :=
  Over.homMk (schemeRingHomDef_27 (f : R →+* S)) (by
    simp only [Over.mk_hom, schemeRingHomDef_27]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem alg_hom_eq_lem_154 : schemeDef_53 (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [schemeDef_53, schemeRingHomDef_27]

theorem eq_of_alg_hom_lem_131 (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    schemeDef_53 (f'.comp f) = schemeDef_53 f' ≫ schemeDef_53 f := by
  ext1
  simp [schemeDef_53, schemeRingHomDef_27, ← Spec.map_comp]
  rfl

def auxDef_7842 (f : R →ₐ[K] S) : A.AuxStruct13 (algebraMap K R) →* A.AuxStruct13 (algebraMap K S) where
  toFun P := schemeDef_53 f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end AuxNs6036

open AuxNs6036

variable {K : aux_decl_563} {A : AuxNs6036 K} {r : ℕ} (c : A.AuxNs6103 (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def schemeRingHomAlgHomDef (aux_sym_6589 : ∀ i k, c.ringHomDef_45 k (ρ i) = 0)
    (hk : ∀ k q, c.ringHomDef_45 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : AuxNs3260 ρ where
  aux_sym_3628 R _ _ := Additive (A.AuxStruct13 (algebraMap K R))
  group R _ _ := inferInstance
  map f := (auxDef_7842 f).toAdditive
  map_id P := by
    change schemeDef_53 (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [alg_hom_eq_lem_154, Category.id_comp]
  map_map f f' P := by
    change schemeDef_53 f' ≫ schemeDef_53 f ≫ Additive.toMul P = schemeDef_53 (f'.comp f) ≫ Additive.toMul P
    rw [eq_of_alg_hom_lem_131, Category.assoc]
  aux_sym_6738 P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = aux_sym_42 P.toMul.left _ (c.ratio j i)
  AuxStruct170 _ := True
  aux_sym_4741 _ := trivial
  aux_sym_4737 := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => aux_sym_42 P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.eq_of_scheme_lem_266 hP, fun i => ?_⟩
    rw [aeval_def, ← c.eval_eq_of_mvpoly_lem_24 _ hP, aux_sym_6589, aux_eq_lem_2738 hP, map_zero]
  aux_sym_4273 := by
    intro R _ _ j x _ hxj hρ
    have surj := c.aux_surjective_lem_11 j
    let φ := (c.ringHomDef_45 j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.ringHomDef_45 j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [AuxNs6036.AuxNs6103.ringHomDef_45, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, aux_sym_1515⟩ := c.aux_lem_593 φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = aux_sym_42 P.left _ (c.ratio j i)
    rw [aux_sym_1515]
    have := hφ (X i)
    simp only [AuxNs6036.AuxNs6103.ringHomDef_45, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.aux_eq_lem_8915 hP hQ fun i => (hx i).symm.trans (hy i)
  fld_2793 := by
    rintro R _ _ P i j x y ⟨h_step_48230, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi h_step_48230
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.iff_of_scheme_lem_5 hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  aux_sym_8828 := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := le_of_ring_hom_lem_13 hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = aux_sym_42 (schemeRingHomDef_27 (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := ideal_ring_hom_iff_of_scheme_lem P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem aux_lem_7870 : AuxNs2792 := by
  intro K A r c
  obtain ⟨n, ρ, hh, aux_sym_6589, hk⟩ := aux_lem_11871 c
  refine ⟨n, ρ, schemeRingHomAlgHomDef c ρ aux_sym_6589 hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = aux_sym_42 P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = aux_sym_42 P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end AuxNs4536
