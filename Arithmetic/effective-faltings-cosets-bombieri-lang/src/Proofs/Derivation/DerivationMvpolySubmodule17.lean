import Proofs.NumberField.NumberFieldMvpolyFinrank113
import Proofs.NumberField.NumberFieldLe7

noncomputable section
namespace aux_sym_5167.AuxNs890
open MvPolynomial AuxNs3151

variable {F : Type} [Field F] {r : ℕ}

private theorem of_mvpoly_ideal_lem {ι κ : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    {ρ' : κ → MvPolynomial (Fin (r + 1)) F} (h : ∀ i, ρ i ∈ Ideal.span (Set.range ρ'))
    {L : Type} [Field L] [Algebra F L] {x y : Fin (r + 1) → L} (hT : AuxNs332 ρ' x y) :
    AuxNs332 ρ x y := by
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

theorem aux_lem_10817 : auxDef_7031 := by
  intro c A B C hA F _ _ r ι ρ deg g e hρ _ s hs
  obtain ⟨t, ht, h_step_26873⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  have hidx : ∀ p : t, ∃ i, ρ i = p := fun p => ht p.2
  choose idx hidx using hidx
  set ρ' : t → MvPolynomial (Fin (r + 1)) F := fun p => ρ (idx p)
  have hmem : ∀ i, ρ i ∈ Ideal.span (Set.range ρ') := by
    intro i
    have hi : ρ i ∈ Submodule.span (MvPolynomial (Fin (r + 1)) F) (Set.range ρ) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [h_step_26873] at hi
    have hsub : (t : Set (MvPolynomial (Fin (r + 1)) F)) ⊆ Set.range ρ' := fun p hp =>
      ⟨⟨p, hp⟩, hidx ⟨p, hp⟩⟩
    exact Ideal.span_mono hsub hi
  let s' : AuxNs134 ρ' :=
    { m := s.m, M := s.M, N := s.N, σ := s.σ, pos := s.pos, homogeneous := s.homogeneous
      glue := fun L _ _ x y hT => s.glue L x y (of_mvpoly_ideal_lem hmem hT)
      aux_sym_931 := fun L _ _ x y hT => s.aux_sym_931 L x y (of_mvpoly_ideal_lem hmem hT) }
  have hs' : s'.mvpolyAevalDef_60 g := fun L _ _ x y hT hg hσ => hs L x y (of_mvpoly_ideal_lem hmem hT) hg hσ
  set n := Fintype.card t + (r + 1) + ∑ p : t, deg (idx p) + (2 * s.m + s.M)
  have aux_sym_8921 : ∀ p : t, ∃ δ ≤ n, (ρ' p).IsHomogeneous δ := fun p =>
    ⟨deg (idx p), by
      have := Finset.single_le_sum (f := fun q : t => deg (idx q)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p)
      omega, hρ _⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z : Fin (r + 1) → F, (∀ p, aeval z (ρ' p) = 0) → aeval z g ≠ 0 →
      Height.logHeight z ≤ K :=
    ⟨_, fun z hz h_step_5611 => hA n r F t ρ' g s' hs' (by omega) (by omega) aux_sym_8921
      (by simp only [s']; omega) F z (Set.mem_univ _) hz h_step_5611⟩
  refine (aux_lem_30846 F r K).subset fun P ⟨hP, h_step_38128⟩ => hK P.rep (fun p => ?_) ?_
  · simpa [ρ', coe_aeval_eq_eval] using hP (idx p)
  · simpa [coe_aeval_eq_eval] using h_step_38128

end aux_sym_5167.AuxNs890
