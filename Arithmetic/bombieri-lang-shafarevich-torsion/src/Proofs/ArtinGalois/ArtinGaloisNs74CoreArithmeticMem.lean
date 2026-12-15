module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic2.AbelianHeights.RelativeForm Arithmetic2.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74

variable [Algebra ArtinGaloisStruct462 ℂ]

theorem core_arithmetic_mem_lem_502 (L : Ground) [NumberField L] : ∃ Z : Finset ℂ,
    (∀ z ∈ Z, ∃ q : ArtinGaloisStruct462, z = algebraMap ArtinGaloisStruct462 ℂ q) ∧
      ∀ N : Subfield ℂ, (∀ z ∈ Z, z ∈ N) → ∀ c, ArtinGaloisStruct12 L c ∈ N := by
  classical
  let b := Module.finBasis ℚ L
  refine ⟨Finset.univ.image fun k => ArtinGaloisStruct12 L (b k), ?_, ?_⟩
  · intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(b k : ArtinGaloisStruct462), rfl⟩
  · intro N hN c
    rw [← b.sum_repr c, map_sum]
    refine Subfield.sum_mem N fun k _ => ?_
    rw [map_rat_smul, Rat.smul_def]
    exact N.mul_mem (SubfieldClass.ratCast_mem N _)
      (hN _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

theorem mvpoly_poly_eq_lem_2018 {L : Ground} {G : ℕ} {ρ : ℂ ≃+* ℂ} (hρ : ConvexMeasureFixedNs ρ L) {u : Fin G → ℂ}
    (hu : ∀ i, ρ (u i) = u i) {l : MvPolynomial (Fin G) ArtinGaloisStruct462} (hl : IsMvpolyPolyCoeffMemPred4 L l) :
    ρ (MvPolynomial.aeval u l) = MvPolynomial.aeval u l := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact hρ ⟨l.coeff d, (hl d).1⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

def artinGaloisDef_344 (L : Ground) : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ConvexMeasureFixedNs σ L}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} hσ hτ c => by
    change σ (τ (ArtinGaloisStruct12 L c)) = ArtinGaloisStruct12 L c
    rw [hτ c, hσ c]
  inv_mem' := fun {σ} hσ c => by
    change σ.symm (ArtinGaloisStruct12 L c) = ArtinGaloisStruct12 L c
    rw [RingEquiv.symm_apply_eq, hσ c]

theorem artin_galois_prop_lem_1718 (I : Subgroup (ℂ ≃+* ℂ)) (L : Ground) [NumberField L] : ∃ (R : Type) (_ : Fintype R)
    (τ : Option R → ℂ ≃+* ℂ), τ none = 1 ∧ (∀ r, τ r ∈ I) ∧
      (∀ r r', ConvexMeasureFixedNs ((τ r')⁻¹ * τ r) L → r = r') ∧
      ∀ σ ∈ I, ∃ π : Option R ≃ Option R, ∀ r, ConvexMeasureFixedNs ((τ (π r))⁻¹ * (σ * τ r)) L := by
  classical
  let H : Subgroup I := (artinGaloisDef_344 L).subgroupOf I
  have artin_galois_eq_lem_782 : ∀ a b : I, (QuotientGroup.mk a : I ⧸ H) = QuotientGroup.mk b ↔
      ConvexMeasureFixedNs ((a : ℂ ≃+* ℂ)⁻¹ * b) L := fun a b => by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rfl
  have hinj : Function.Injective fun q : I ⧸ H => ((q.out : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp (ArtinGaloisStruct12 L) := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', artin_galois_eq_lem_782]
    intro c
    have := congrArg (fun f : L →+* ℂ => (q.out : ℂ ≃+* ℂ).symm (f c)) h
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      RingEquiv.symm_apply_apply] at this
    change (q.out : ℂ ≃+* ℂ).symm ((q'.out : ℂ ≃+* ℂ) (ArtinGaloisStruct12 L c)) = ArtinGaloisStruct12 L c
    exact this.symm
  have : Finite (I ⧸ H) := Finite.of_injective _ hinj
  let R := {q : I ⧸ H // q ≠ QuotientGroup.mk 1}
  let e : Option R ≃ I ⧸ H := Equiv.optionSubtypeNe _
  let h_step_hyp_36846 : Option R → I := fun r => r.elim 1 fun q => q.1.out
  have he : ∀ r, (QuotientGroup.mk (h_step_hyp_36846 r) : I ⧸ H) = e r := by
    rintro (_ | q)
    · rfl
    · exact QuotientGroup.out_eq' q.1
  refine ⟨R, Fintype.ofFinite R, fun r => h_step_hyp_36846 r, rfl, fun r => (h_step_hyp_36846 r).2, ?_, ?_⟩
  · intro r r' h
    rw [← artin_galois_eq_lem_782, he, he] at h
    exact (e.injective h).symm
  · intro σ hσ
    refine ⟨(e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm, fun r => ?_⟩
    have key : (QuotientGroup.mk (h_step_hyp_36846 ((e.trans (MulAction.toPerm (⟨σ, hσ⟩ : I))).trans e.symm r)) :
        I ⧸ H) = QuotientGroup.mk (⟨σ, hσ⟩ * h_step_hyp_36846 r) := by
      rw [he, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
        MulAction.toPerm_apply, ← he]
      rfl
    exact (artin_galois_eq_lem_782 _ _).mp key

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs74
