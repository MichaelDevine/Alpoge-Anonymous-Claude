module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394

theorem artin_galois_mem_lem_374 {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosure F E]
    (L : IntermediateField F E) {a : E} (h : ∀ τ : E ≃ₐ[F] E, (∀ t ∈ L, τ t = t) → τ a = a) : a ∈ L := by
  have : IsGalois F E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact fun τ hτ => h τ ((IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ)

theorem artin_galois_eq_lem_1816 (S : MatrixLinearNs708) (τ : S.E ≃ₐ[S.k] S.E) {p : S.G.CoreArithmeticNs62 S.E} {x : Fin (S.r + 1) → S.E} (h : p.ConvexMeasureNs74 x) :
    (S.arithmeticAction τ p).ConvexMeasureNs74 fun l => τ (x l) := by
  exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) h

theorem artin_galois_prop_of_fin_place_lem {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {F : Type}
    [Field F] [NumberField F] (w : NumberField.FinitePlace F) {x : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : x o = 1) :
    IsFinPlacePropPred2 Λ w x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => w (x l)) Finset.univ_nonempty
  refine ⟨m, hΛ m, fun h0 => ?_, fun l => hm l (Finset.mem_univ l)⟩
  have h1 := hm o (Finset.mem_univ o)
  rw [ho, h0, map_one, map_zero] at h1
  exact absurd h1 (by norm_num)

end Corollaries.LogCotangent.ArtinGaloisNs2394
