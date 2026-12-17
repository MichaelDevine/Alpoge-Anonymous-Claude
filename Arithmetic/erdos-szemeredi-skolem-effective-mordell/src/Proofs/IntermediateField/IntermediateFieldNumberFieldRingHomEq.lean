import Proofs.Galois.GaloisIntermediateFieldNumberField16
import Proofs.NumberField.NumberFieldSubmoduleRingHomDefs

namespace AuxNs372

open CategoryTheory AlgebraicGeometry NumberField AuxNs1944
variable {K F M : AuxStruct297}

theorem eq_of_ring_hom_lem_208 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AuxNs4256 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : aux_sym_3628 A i) :
    (aux_sym_3628.map A ψ h P).aux_decl_92 = schemeRingHomDef_27 ψ ≫ P.aux_decl_92 := rfl

theorem injective_of_ring_hom_lem_3 {K R R' : Type} [Field K] [Field R] [Field R'] (A : AuxNs4256 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (aux_sym_3628.map A ψ h) := by
  intro P Q e
  have : Flat (schemeRingHomDef_27 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (schemeRingHomDef_27 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (schemeRingHomDef_27 ψ)
  exact aux_sym_3628.ext ((cancel_epi (schemeRingHomDef_27 ψ)).mp (congrArg aux_sym_3628.aux_decl_92 e))

theorem eq_of_ring_hom_alg_hom_lem_50 (h : ringHomCardDef) {A : AuxNs4256 K} {σ : K →+* ℂ} {e : aux_sym_4014 →+* ℂ}
    (he : e.comp (algebraMap K aux_sym_4014) = σ) {n : ℕ} (hn : n ≠ 0) {P : aux_sym_3628 A σ} (hP : n • P = 0) :
    ∃ Q : AuxStruct92 A, aux_sym_3628.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := AuxStruct92 A) n).ker → (nsmulAddMonoidHom (α := aux_sym_3628 A σ) n).ker :=
    fun Q => ⟨aux_sym_3628.map A e he Q.1, by
      show n • aux_sym_3628.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A aux_sym_4014 (algebraMap K aux_sym_4014) n hn
  have : Finite (nsmulAddMonoidHom (α := aux_sym_3628 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (injective_of_ring_hom_lem_3 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem aux_lem_17536 : Nonempty (aux_sym_4014 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)⟩

theorem aux_mem_lem_2754 [NumberField K] {z : aux_sym_4014} (h : ∀ g : AuxNs181 K, g.1 z = z) : z ∈ K := by
  have := aux_sym_2246.aux_sym_2496 K
  have h1 : z ∈ (⊥ : IntermediateField K aux_sym_4014) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : AuxNs4256 K} {B : AuxNs4256 F} {C : AuxNs4256 M} {a : AuxStruct121 A} {b : AuxStruct121 B} {c : AuxStruct121 C}
end AuxNs372
