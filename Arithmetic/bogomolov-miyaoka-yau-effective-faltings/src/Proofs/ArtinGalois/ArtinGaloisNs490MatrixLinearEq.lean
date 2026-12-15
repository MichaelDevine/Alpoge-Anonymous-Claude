import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

theorem matrix_linear_eq_lem_998 : PolynomialRingsDerivativeNs := by
  intro Λ _ G N hsep
  classical
  set I : Ideal Λ[X] := Ideal.span {G, derivative G} with hI
  suffices h : C N ∈ I.radical by
    obtain ⟨e, he⟩ := h
    exact ⟨e, by simpa [WittSubspaceNs516, map_pow] using he⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hIQ, hQ⟩
  by_contra hN
  let K := FractionRing (Λ[X] ⧸ Q)
  let ψ : Λ[X] →+* K := (algebraMap (Λ[X] ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let ρ : Λ →+* K := ψ.comp C
  have hψ : ∀ p : Λ[X], (p.map ρ).eval (ψ X) = ψ p := by
    intro p
    rw [eval_map]
    have : eval₂RingHom ρ (ψ X) = ψ := by
      ext a <;> simp [ρ]
    exact congrArg (fun f : Λ[X] →+* K => f p) this
  have witt_subspace_eq_zero_lem_174 : ∀ p ∈ I, ψ p = 0 := by
    intro p hp
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ hp)]
  have h_le_hyp_12874 : ρ N ≠ 0 := by
    intro h0
    apply hN
    have h1 : algebraMap (Λ[X] ⧸ Q) K (Ideal.Quotient.mk Q (C N)) = 0 := h0
    rw [← map_zero (algebraMap (Λ[X] ⧸ Q) K)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ K h1)
  obtain ⟨a, b, hab⟩ := hsep K ρ h_le_hyp_12874
  have h := congrArg (eval (ψ X)) hab
  rw [derivative_map] at h
  simp only [eval_add, eval_mul, eval_one, hψ] at h
  rw [witt_subspace_eq_zero_lem_174 G (Ideal.subset_span (by simp)),
    witt_subspace_eq_zero_lem_174 (derivative G) (Ideal.subset_span (by simp))] at h
  simp at h

end Arithmetic2.MilnorWood.ArtinGaloisNs490
