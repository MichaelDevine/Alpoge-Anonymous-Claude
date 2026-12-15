module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra ArtinGaloisStruct462 ℂ] {K L : Ground} {A : AbelianVariety K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ}

theorem artin_galois_prop_lem_236 (𝒞 : CombinatoricsGraphNs30 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent ArtinGaloisStruct462 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b)) (i : ι) : IsMvpolyPolyExistsPred264 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b) (artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) := by
  obtain ⟨u₀, l, Φ, hE⟩ := 𝒞.equations
  obtain ⟨h_zmod_eq_hyp_14, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hE i
  set u := ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b
  set F : IntermediateField ArtinGaloisStruct462 ℂ := adjoin ArtinGaloisStruct462 (Set.range u)
  let v : Fin G → F := fun j => ⟨u j, subset_adjoin ArtinGaloisStruct462 _ ⟨j, rfl⟩⟩
  have zmodDef_48 : ∀ P : MvPolynomial (Fin G) ArtinGaloisStruct462,
      MvPolynomial.aeval u P = algebraMap F ℂ (MvPolynomial.aeval v P) := fun P =>
    MvPolynomial.aeval_algebraMap_apply ℂ v P
  have hl : l i ≠ 0 := by
    intro h
    obtain ⟨c, -, hc⟩ := h_zmod_eq_hyp_14.leading
    rw [h, map_zero, zero_mul] at hc
    exact 𝒞.ne (Nat.cast_eq_zero.mp hc.symm)
  have hc : MvPolynomial.aeval u (l i) ≠ 0 := fun h =>
    hl (algebraicIndependent_iff_injective_aeval.mp hu (h.trans (map_zero _).symm))
  have hcomp : (algebraMap F ℂ).comp (MvPolynomial.aeval v).toRingHom = (MvPolynomial.aeval u).toRingHom :=
    RingHom.ext fun P => (zmodDef_48 P).symm
  have hz : IsIntegral F (MvPolynomial.aeval u (l i) * artin_galois_eq_lem_56 𝒞.p 𝒞.f b i) := by
    refine ⟨(Φ i).map (MvPolynomial.aeval v).toRingHom, h_zmod_eq_hyp_14.monic.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 b hb
  have hA : MvPolynomial.aeval u (l i) ∈ algebraicClosure F ℂ := by
    rw [zmodDef_48]
    exact (algebraicClosure F ℂ).algebraMap_mem _
  have hr : artin_galois_eq_lem_56 𝒞.p 𝒞.f b i = MvPolynomial.aeval u (l i) * artin_galois_eq_lem_56 𝒞.p 𝒞.f b i / MvPolynomial.aeval u (l i) :=
    (mul_div_cancel_left₀ _ hc).symm
  change IsAlgebraic F _
  rw [← mem_algebraicClosure_iff, hr]
  exact div_mem (mem_algebraicClosure_iff'.mpr hz) hA

theorem artin_galois_mem_lem_1210 (𝒞 : CombinatoricsGraphNs30 A L W ι G δ n) {b : W} (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent ArtinGaloisStruct462 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b)) :
    ∀ y ∈ adjoin ArtinGaloisStruct462 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2), IsMvpolyPolyExistsPred264 (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b) y := by
  set F : IntermediateField ArtinGaloisStruct462 ℂ := adjoin ArtinGaloisStruct462 (Set.range (ncard_supp_eq_zero_of_lin_indep_lem 𝒞.p 𝒞.f b))
  have hle : adjoin ArtinGaloisStruct462 (Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2) ≤
      (algebraicClosure F ℂ).restrictScalars ArtinGaloisStruct462 := by
    rw [adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
    rw [← div_div_div_cancel_right₀ hb (𝒞.p b a.1) (𝒞.p b a.2)]
    exact div_mem (mem_algebraicClosure_iff.mpr (artin_galois_prop_lem_236 𝒞 hb hu a.1))
      (mem_algebraicClosure_iff.mpr (artin_galois_prop_lem_236 𝒞 hb hu a.2))
  intro y hy
  have h := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at h
  exact h

end Arithmetic2.AbelianHeights.RelativeForm.ArtinGaloisNs2850
