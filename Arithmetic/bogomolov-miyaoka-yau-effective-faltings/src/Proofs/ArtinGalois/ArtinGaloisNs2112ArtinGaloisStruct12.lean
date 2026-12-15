import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace ArtinGaloisNs1094

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ArtinGaloisStruct12 {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem artin_galois_mem_lem_1278 {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ ArtinGaloisStruct12 (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [ArtinGaloisStruct12, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem submodule_mem_lem_6 {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (ArtinGaloisStruct12 (L := L) τ) x) :
    x ∈ ArtinGaloisStruct12 (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem artin_galois_mem_lem_500 {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ ArtinGaloisStruct12 (L := L) τ :=
  (artin_galois_mem_lem_1278 τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem artin_galois_prop_lem_30 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, artin_galois_mem_lem_500 τ a⟩ : ArtinGaloisStruct12 (L := L) τ)) := by
  set E := ArtinGaloisStruct12 (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, artin_galois_mem_lem_500 τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have mvpoly_poly_coeff_eq_lem_106 : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ mvpoly_poly_coeff_eq_lem_106).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((artin_galois_mem_lem_1278 τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end ArtinGaloisNs1094

theorem ArtinGaloisNs1094 : IsArtinGaloisEqPred524 := by
  intro h_le_hyp_8554 hSub L K _ _ _ _ X Δ p m τ f h_step_hyp_26934
  obtain ⟨hτ, hf, -⟩ := h_le_hyp_8554 L K X Δ p m τ f h_step_hyp_26934
  exact ⟨ArtinGaloisNs1094.ArtinGaloisStruct12 τ, fun a => ⟨τ a, ArtinGaloisNs1094.artin_galois_mem_lem_500 τ a⟩,
    fun i => ⟨f i, (ArtinGaloisNs1094.artin_galois_mem_lem_1278 τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    ArtinGaloisNs1094.submodule_mem_lem_6 τ, ArtinGaloisNs1094.artin_galois_prop_lem_30 τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end Arithmetic2.ArtinGaloisNs2112
