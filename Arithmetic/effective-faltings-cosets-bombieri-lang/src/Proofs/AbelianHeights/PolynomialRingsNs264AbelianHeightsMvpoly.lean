import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeights636
import Proofs.AbelianHeights.AmpleCotangentLogHeightLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open MvPolynomial AmpleCotangent

variable {F : Type} [Field F] {r : ℕ}

private theorem abelian_heights_prop_of_mvpoly_poly_lem {ι κ : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    {ρ' : κ → MvPolynomial (Fin (r + 1)) F} (h : ∀ i, ρ i ∈ Ideal.span (Set.range ρ'))
    {L : Type} [Field L] [Algebra F L] {x y : Fin (r + 1) → L} (hT : Tangent2 ρ' x y) :
    Tangent2 ρ x y := by
  refine ⟨hT.1, fun i => ?_⟩
  let I : Ideal (MvPolynomial (Fin (r + 1)) F) :=
    { carrier := {p | aeval x p = 0 ∧ ∑ l, y l * aeval x (pderiv l p) = 0}
      add_mem' := by
        rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
        refine ⟨by simp [hp, hq], ?_⟩
        simp only [map_add, mul_add, Finset.sum_add_distrib, hp', hq', add_zero]
      zero_mem' := by simp
      smul_mem' := by
        rintro a p ⟨hp, hp'⟩
        refine ⟨by simp [hp], ?_⟩
        have hl : ∀ l, y l * aeval x (pderiv l (a * p)) =
            aeval x a * (y l * aeval x (pderiv l p)) := by
          intro l
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, zero_mul, add_zero]
          ring
        simp only [smul_eq_mul, Finset.sum_congr rfl fun l _ => hl l, ← Finset.mul_sum, hp',
          mul_zero] }
  have hle : Ideal.span (Set.range ρ') ≤ I := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hT.2 j)
  exact hle (h i)

theorem abelian_heights_eq_lem_1060 : IsAbelianHeightsEqPred594 := by
  intro c A B C hA F _ _ r ι ρ deg g e hρ _ s hs
  obtain ⟨t, ht, h_mem_hyp_2074⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  have hidx : ∀ p : t, ∃ i, ρ i = p := fun p => ht p.2
  choose idx hidx using hidx
  set ρ' : t → MvPolynomial (Fin (r + 1)) F := fun p => ρ (idx p)
  have hmem : ∀ i, ρ i ∈ Ideal.span (Set.range ρ') := by
    intro i
    have hi : ρ i ∈ Submodule.span (MvPolynomial (Fin (r + 1)) F) (Set.range ρ) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [h_mem_hyp_2074] at hi
    have hsub : (t : Set (MvPolynomial (Fin (r + 1)) F)) ⊆ Set.range ρ' := fun p hp =>
      ⟨⟨p, hp⟩, hidx ⟨p, hp⟩⟩
    exact Ideal.span_mono hsub hi
  let s' : WittSubspaceNs30 ρ' :=
    { m := s.m, M := s.M, N := s.N, σ := s.σ, pos := s.pos, homogeneous := s.homogeneous
      glue := fun L _ _ x y hT => s.glue L x y (abelian_heights_prop_of_mvpoly_poly_lem hmem hT)
      polynomialRingsDef_106 := fun L _ _ x y hT => s.polynomialRingsDef_106 L x y (abelian_heights_prop_of_mvpoly_poly_lem hmem hT) }
  have hs' : s'.IsMvpolyPolyPropPred130 g := fun L _ _ x y hT hg hσ => hs L x y (abelian_heights_prop_of_mvpoly_poly_lem hmem hT) hg hσ
  set n := Fintype.card t + (r + 1) + ∑ p : t, deg (idx p) + (2 * s.m + s.M)
  have IsPolyCoeffNatDegLePred6 : ∀ p : t, ∃ δ ≤ n, (ρ' p).IsHomogeneous δ := fun p =>
    ⟨deg (idx p), by
      have := Finset.single_le_sum (f := fun q : t => deg (idx q)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p)
      omega, hρ _⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z : Fin (r + 1) → F, (∀ p, aeval z (ρ' p) = 0) → aeval z g ≠ 0 →
      Height.logHeight z ≤ K :=
    ⟨_, fun z hz h_ne_zero_hyp_186 => hA n r F t ρ' g s' hs' (by omega) (by omega) IsPolyCoeffNatDegLePred6
      (by simp only [s']; omega) F z (Set.mem_univ _) hz h_ne_zero_hyp_186⟩
  refine (abelian_heights_eq_lem_3006 F r K).subset fun P ⟨hP, h_tot_deg_le_hyp_60⟩ => hK P.rep (fun p => ?_) ?_
  · simpa [ρ', coe_aeval_eq_eval] using hP (idx p)
  · simpa [coe_aeval_eq_eval] using h_tot_deg_le_hyp_60

end Arithmetic2.PolynomialRingsNs264
