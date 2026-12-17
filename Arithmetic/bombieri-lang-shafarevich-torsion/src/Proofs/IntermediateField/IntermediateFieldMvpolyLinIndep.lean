module
public import Proofs.General.AuxLemmas259
public import Proofs.Galois.GaloisIntermediateFieldNumberField4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs1853

open scoped TensorProduct
open Algebra.TensorProduct MvPolynomial

section Model

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E']
  (R : Subalgebra K E) (φ : E →ₐ[K] E')

def auxDef_4792 : L ⊗[K] R →ₐ[L] E' :=
  lift (Algebra.ofId L E') (φ.comp R.val) fun _ _ => Commute.all _ _

theorem aux_eq_lem_12668 (l : L) (r : R) :
    auxDef_4792 R φ (l ⊗ₜ r) = algebraMap L E' l * φ r := by
  simp [auxDef_4792]

theorem aux_injective_lem_26
    (aux_sym_8385 : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) :
    Function.Injective (auxDef_4792 (L := L) R φ) := by
  let b := Module.Free.chooseBasis K R
  let b' := Algebra.TensorProduct.basis L b
  have hK : LinearIndependent K (fun i => (b i : E)) :=
    b.linearIndependent.map' R.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hL : LinearIndependent L (auxDef_4792 R φ ∘ b') := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have h := aux_sym_8385 _ _ (hK.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
    have h2 := h.comp _ s.equivFin.injective
    convert h2 using 1
    funext i
    simp [b', aux_eq_lem_12668]
  have key : ∀ t, auxDef_4792 R φ t =
      Finsupp.linearCombination L (auxDef_4792 R φ ∘ b') (b'.repr t) := fun t => by
    conv_lhs => rw [← b'.linearCombination_repr t]
    exact Finsupp.apply_linearCombination L (auxDef_4792 R φ).toLinearMap _ _
  intro t₁ t₂ h
  exact b'.repr.injective ((show Function.Injective _ from hL) (by rw [← key, ← key, h]))

def ringHomAlgHomDef_41 : R →+* (auxDef_4792 (L := L) R φ).range :=
  (auxDef_4792 R φ).rangeRestrict.toRingHom.comp (includeRight : R →ₐ[K] L ⊗[K] R).toRingHom

theorem aux_eq_lem_14970 (r : R) : (ringHomAlgHomDef_41 (L := L) R φ r : E') = φ r := by
  simp [ringHomAlgHomDef_41, aux_eq_lem_12668]

theorem alg_hom_lem_32 (k : K) :
    ringHomAlgHomDef_41 (L := L) R φ (algebraMap K R k) =
      algebraMap L (auxDef_4792 (L := L) R φ).range (algebraMap K L k) := by
  apply Subtype.ext
  rw [aux_eq_lem_14970]
  change φ (algebraMap K E k) = algebraMap L E' (algebraMap K L k)
  rw [φ.commutes, IsScalarTower.algebraMap_apply K L E']

theorem alg_hom_lem_133 (l : L) (r : R) :
    (auxDef_4792 R φ).rangeRestrict (l ⊗ₜ r) =
      algebraMap L (auxDef_4792 (L := L) R φ).range l * ringHomAlgHomDef_41 R φ r := by
  apply Subtype.ext
  simp [aux_eq_lem_14970, aux_eq_lem_12668]

theorem alg_hom_eq_lem_41 (hinj : Function.Injective (auxDef_4792 (L := L) R φ))
    (r : R) : (AlgEquiv.ofInjective _ hinj).symm (ringHomAlgHomDef_41 R φ r) = (1 : L) ⊗ₜ r := by
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [aux_eq_lem_14970, AlgEquiv.ofInjective_apply, aux_eq_lem_12668, map_one, one_mul]

theorem aux_lem_21187 (hR : R.FG) : (auxDef_4792 (L := L) R φ).range.FG := by
  have : Algebra.FiniteType K R := ⟨(Subalgebra.fg_top R).2 hR⟩
  rw [← Algebra.map_top]
  exact (Algebra.FiniteType.out : (⊤ : Subalgebra L (L ⊗[K] R)).FG).map _

theorem of_alg_hom_subfield_lem_4 (hR : IsFractionRing R E)
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsFractionRing (auxDef_4792 (L := L) R φ).range E' := by
  set A := (auxDef_4792 (L := L) R φ).range
  have hφ : ∀ r : R, φ r ∈ A := fun r =>
    aux_eq_lem_14970 (L := L) R φ r ▸ (ringHomAlgHomDef_41 (L := L) R φ r).2
  have aux_sym_446 : Subfield.closure (A : Set E') = ⊤ := by
    rw [_root_.eq_top_iff, ← hgen, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
    · exact Subfield.subset_closure (A.algebraMap_mem l)
    · obtain ⟨r, t, -, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      rw [map_div₀]
      exact div_mem (Subfield.subset_closure (hφ r)) (Subfield.subset_closure (hφ t))
  refine IsFractionRing.of_field A E' fun z => ?_
  have hz : z ∈ Subfield.closure (A : Set E') := aux_sym_446 ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hA : Subring.closure (A : Set E') = A.toSubring := Subring.closure_eq A.toSubring
  rw [hA] at hy hw
  exact ⟨⟨y, hy⟩, ⟨w, hw⟩, rfl⟩

theorem aux_lem_10196 {ι : Type} (x : ι → R)
    (hx : AlgebraicIndependent K fun i => (x i : E))
    (hinj : Function.Injective (auxDef_4792 (L := L) R φ)) :
    AlgebraicIndependent L fun i => φ (x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let h_step_42480 : MvPolynomial ι K →ₐ[K] R := aeval x
  have haK : Function.Injective h_step_42480 := by
    intro p q h
    apply hx
    have h2 := congrArg R.val h
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval] at h2
  have aux_sym_5060 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id L L) h_step_42480) :=
    Module.Flat.lTensor_preserves_injective_linearMap h_step_42480.toLinearMap haK
  have heq : (aeval fun i => φ (x i) : MvPolynomial ι L →ₐ[L] E') =
      ((auxDef_4792 R φ).comp (Algebra.TensorProduct.map (AlgHom.id L L) h_step_42480)).comp
        (algebraTensorAlgEquiv (σ := ι) K L).symm.toAlgHom := by
    ext i
    simp [algebraTensorAlgEquiv_symm_X, aux_eq_lem_12668, h_step_42480]
  rw [heq]
  exact (hinj.comp aux_sym_5060).comp (algebraTensorAlgEquiv (σ := ι) K L).symm.injective

theorem of_alg_hom_subfield_lem_6 {ι : Type} (x : ι → R)
    (hx : IsTranscendenceBasis K fun i => (x i : E))
    (hinj : Function.Injective (auxDef_4792 (L := L) R φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    IsTranscendenceBasis L fun i => φ (x i) := by
  have hind := aux_lem_10196 R φ x hx.1 hinj
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, ← algebraicClosure.eq_top_iff,
    _root_.eq_top_iff]
  intro y _
  have hy : y ∈ Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) := hgen ▸ trivial
  refine (Subfield.closure_le (t := (algebraicClosure
    (IntermediateField.adjoin L (Set.range fun i => φ (x i))) E').toSubfield)).2 ?_ hy
  rintro _ (⟨l, rfl⟩ | ⟨a, rfl⟩)
  · refine mem_algebraicClosure_iff.2 ?_
    rw [IsScalarTower.algebraMap_apply L (IntermediateField.adjoin L (Set.range fun i => φ (x i)))
      E']
    exact isAlgebraic_algebraMap _
  · refine mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 ?_)
    have ha := (hx.isAlgebraic).isAlgebraic a
    set S := Algebra.adjoin K (Set.range fun i => (x i : E))
    set A := Algebra.adjoin L (Set.range fun i => φ (x i))
    have hle : S ≤ (A.restrictScalars K).comap φ := Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩)
    let ρ : S →+* A := (φ.toRingHom.comp S.val.toRingHom).codRestrict A fun y => hle y.2
    have hρ : Function.Injective ρ := fun y z h =>
      Subtype.val_injective (φ.toRingHom.injective (congrArg Subtype.val h))
    exact ha.ringHom_of_comp_eq ρ φ hρ (RingHom.ext fun _ => rfl)

end Model

section Norm

variable {g : ℕ} {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E]
  [Field E'] [Algebra L E'] [Algebra K E'] [IsScalarTower K L E'] (φ : E →ₐ[K] E')

abbrev aux_sym_125 (m : AuxNs1953 K E g)
    (hinj : Function.Injective (auxDef_4792 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) :
    AuxNs1953 L E' g where
  ring := (auxDef_4792 m.ring φ).range
  fld_143 := aux_lem_21187 m.ring φ m.fld_143
  isFractionRing := of_alg_hom_subfield_lem_4 m.ring φ m.isFractionRing hgen
  coord j := ringHomAlgHomDef_41 m.ring φ (m.coord j)
  isTranscendenceBasis := by
    convert of_alg_hom_subfield_lem_6 m.ring φ m.coord m.isTranscendenceBasis hinj hgen using 1
    funext j
    exact aux_eq_lem_14970 m.ring φ (m.coord j)
  coeff := ringHomAlgHomDef_41 m.ring φ m.coeff
  coeff_ne_zero := by
    intro h
    have h2 : φ (m.coeff : E) = 0 := by rw [← aux_eq_lem_14970 (L := L) m.ring φ, h]; rfl
    exact m.coeff_ne_zero (by simpa using h2)

theorem alg_hom_eq_of_ring_hom_subfield_lem (m : AuxNs1953 K E g)
    (hinj : Function.Injective (auxDef_4792 (L := L) m.ring φ))
    (hgen : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) = ⊤) (s : L →+* ℂ) :
    (aux_sym_125 φ m hinj hgen).integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L)) := by
  unfold AuxNs1953.integralRingHomAlgHomDef
  congr 1
  funext z
  let F : {ψ : (aux_sym_125 φ m hinj hgen).ring →+* ℂ //
      ψ.comp (algebraMap L (aux_sym_125 φ m hinj hgen).ring) = s ∧
        ∀ j, ψ ((aux_sym_125 φ m hinj hgen).coord j) = z j} →
      {χ : m.ring →+* ℂ // χ.comp (algebraMap K m.ring) = s.comp (algebraMap K L) ∧
        ∀ j, χ (m.coord j) = z j} := fun ψ =>
    ⟨ψ.1.comp (ringHomAlgHomDef_41 m.ring φ), RingHom.ext fun k => by
      simp only [RingHom.comp_apply]
      rw [alg_hom_lem_32]
      exact RingHom.congr_fun ψ.2.1 _, fun j => ψ.2.2 j⟩
  have hF : Function.Bijective F := by
    constructor
    · intro ψ₁ ψ₂ h
      have h' : ∀ r, ψ₁.1 (ringHomAlgHomDef_41 m.ring φ r) = ψ₂.1 (ringHomAlgHomDef_41 m.ring φ r) := fun r =>
        RingHom.congr_fun (congrArg Subtype.val h) r
      apply Subtype.ext
      apply RingHom.ext
      intro y
      obtain ⟨t, rfl⟩ := (auxDef_4792 m.ring φ).rangeRestrict_surjective y
      induction t using TensorProduct.inductionOn with
      | tmul l r =>
        rw [alg_hom_lem_133, map_mul, map_mul, h' r]
        congr 1
        exact (RingHom.congr_fun ψ₁.2.1 l).trans (RingHom.congr_fun ψ₂.2.1 l).symm
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    · intro χ
      let _ : Algebra L ℂ := s.toAlgebra
      let _ : Algebra K ℂ := (s.comp (algebraMap K L)).toAlgebra
      have _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
      let h_step_32194 : m.ring →ₐ[K] ℂ := { χ.1 with commutes' := fun k => RingHom.congr_fun χ.2.1 k }
      let Λ : L ⊗[K] m.ring →ₐ[L] ℂ := lift (Algebra.ofId L ℂ) h_step_32194 fun _ _ => Commute.all _ _
      let ψ : (aux_sym_125 φ m hinj hgen).ring →+* ℂ :=
        Λ.toRingHom.comp (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.toRingHom
      have hψ : ∀ r, ψ (ringHomAlgHomDef_41 m.ring φ r) = χ.1 r := fun r => by
        simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgEquiv.coe_toAlgHom]
        rw [alg_hom_eq_lem_41]
        simp [Λ, h_step_32194]
      refine ⟨⟨ψ, RingHom.ext fun l => ?_, fun j => (hψ _).trans (χ.2.2 j)⟩,
        Subtype.ext (RingHom.ext hψ)⟩
      simp [ψ, Λ, RingHom.algebraMap_toAlgebra]
  exact Equiv.tsum_eq (Equiv.ofBijective F hF) (fun χ => (‖χ.1 m.coeff‖₊ : ENNReal) ^ 2)

end Norm

variable {K L E E' : Type} [Field K] [Field L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']

theorem of_ring_hom_alg_hom_lem_42 {φ : E →+* E'}
    (hc : IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) :
    letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
    ∃ φK : E →ₐ[K] E', (φK : E →+* E') = φ ∧
      (∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φK ∘ x)) ∧
      Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φK) = ⊤ := by
  obtain ⟨hsq, aux_sym_8385, hgen⟩ := hc
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  refine ⟨{ φ with commutes' := fun k => RingHom.congr_fun hsq k }, rfl, ?_, hgen⟩
  have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
  have h₂ : (algebraMap L E').toAlgebra = ‹Algebra L E'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [h₁, h₂] at aux_sym_8385
  exact aux_sym_8385

theorem ring_hom_alg_hom_eq_lem_36 {g : ℕ} {φ : E →+* E'}
    (hc : IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) (m : AuxNs1953 K E g) :
    ∃ m' : AuxNs1953 L E' g, (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L)) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_step_497, h_step_41060⟩ := of_ring_hom_alg_hom_lem_42 hc
  have hinj := aux_injective_lem_26 m.ring φK h_step_497
  exact ⟨aux_sym_125 φK m hinj h_step_41060, fun j => aux_eq_lem_14970 m.ring φK (m.coord j),
    aux_eq_lem_14970 m.ring φK m.coeff, fun s => alg_hom_eq_of_ring_hom_subfield_lem φK m hinj h_step_41060 s⟩

theorem of_ring_hom_alg_hom_lem_37 {ι : Type} {φ : E →+* E'}
    (hc : IsCompositumInternal (algebraMap K L) (algebraMap K E) (algebraMap L E') φ) {x : ι → E}
    (hx : AlgebraicIndependent K x) : AlgebraicIndependent L (φ ∘ x) := by
  letI : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨φK, rfl, h_step_497, -⟩ := of_ring_hom_alg_hom_lem_42 hc
  have hinj := aux_injective_lem_26 (⊤ : Subalgebra K E) φK h_step_497
  exact aux_lem_10196 (⊤ : Subalgebra K E) φK (fun i => ⟨x i, trivial⟩) hx hinj

end aux_sym_5167.aux_sym_6953.Dual.AuxNs1853
