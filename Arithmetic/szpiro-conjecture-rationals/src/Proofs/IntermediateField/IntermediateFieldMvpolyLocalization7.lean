module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open MvPolynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem aux_lem_11915 {ι : Type} {v : ι → E}
    (aux_sym_6589 : AlgebraicIndependent K v) (n : ℕ) : AlgebraicIndependent K fun i ↦ v i + n := by
  let shift (m : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i ↦ X i + C m
  have hinv : Function.LeftInverse (shift (-n)) (shift n) := fun p ↦ by
    rw [← AlgHom.comp_apply, show (shift (-n)).comp (shift n) = AlgHom.id K _ from
      algHom_ext fun i ↦ by simp [shift]]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at aux_sym_6589 ⊢
  have : aeval (fun i ↦ v i + n) = (aeval v).comp (shift n) :=
    algHom_ext fun i ↦ by simp [shift]
  rw [this]
  exact aux_sym_6589.comp hinv.injective

private theorem alg_hom_eq_lem_43 [IsAlgClosed E] {B : Set E}
    (hB : IsTranscendenceBasis K ((↑) : B → E)) (n : ℕ) :
    ∃ f : E →ₐ[K] E, ∀ b ∈ B, f b = b + n := by
  have := hB.isAlgebraic_field
  let L := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let g : L →ₐ[K] E := (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
      (algebraicIndependent_iff_injective_aeval.1
        (aux_lem_11915 hB.1 n))).comp hB.1.aevalEquivField.symm.toAlgHom
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (L := L) (M := E) (E := E) g
  refine ⟨f, fun b hb ↦ ?_⟩
  have hbL : (⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ : L) =
      hB.1.aevalEquivField
        (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (X ⟨b, hb⟩)) :=
    Subtype.ext (by rw [hB.1.aevalEquivField_algebraMap_apply_coe, aeval_X])
  have hfb : f b = g ⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ := by
    rw [← hf]
    rfl
  rw [hfb, hbL]
  simp [g, IsFractionRing.lift_algebraMap]

theorem aux_lem_17281 : algHomDef_50 := by
  intro K E _ _ _ _ _ S hS h_step_20424 x hx
  by_contra hxt
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hmem (n : ℕ) : x + n ∈ S := by
    obtain ⟨f, hf⟩ := alg_hom_eq_lem_43 hB n
    simpa [hf x (hxB rfl)] using h_step_20424 f x hx
  exact Set.infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hmem hS

end AuxNs3019
