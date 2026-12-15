import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1254

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem artin_galois_mem_lem_892 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (j : CoreArithmeticValuesNs2 Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.CoreArithmeticNs3758} (h : g ∈ M.CoreArithmeticNs16 β) : g ∈ (M.move j).CoreArithmeticNs16 β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.convex_measure_le_lem_14 j).R := (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 Ω F _ g).mpr (h1 (x.convex_measure_le_lem_14 j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_892 Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.matrix_linear_eq_lem_3368 β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end ArtinGaloisNs1254

theorem ArtinGaloisNs1254 : SchemesCurvesNs148 := by
  intro k combinatorics_graph_lt_lem_326 val_fld_1706 val_fld_5804 L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := combinatorics_graph_lt_lem_326 L Ω F t h C Φ
  obtain ⟨a, ha0, matrix_linear_exists_of_mvpoly_poly_lem_80⟩ := val_fld_5804 L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.artin_galois_eq_lem_4804 h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : ArtinGaloisDefsNs6 L t, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel X b.1 M ∧ MatrixLinearNs364 M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := val_fld_1706 L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ h_step_hyp_8892 using hfm
  have matrix_linear_eq_lem_8968 : ∀ (b : ArtinGaloisDefsNs6 L t) (i : (S₀ b).ι), Nonempty (Place L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L ((S₀ b).K i))
  let R₀ : ∀ b : ArtinGaloisDefsNs6 L t, Finset (S₀ b).CoreArithmeticNs3758 := fun b =>
    (S₀ b).convexMeasureDef_14 ∪ Finset.univ.image fun i => (⟨i, (matrix_linear_eq_lem_8968 b i).some⟩ : (S₀ b).CoreArithmeticNs3758)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : ArtinGaloisDefsNs6 L t, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), CoreArithmeticNs2878 b.1 M ∧ MatrixLinearNs364 M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, ArtinGaloisNs1820 b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.CoreArithmeticNs3758, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.convexMeasureDef_14, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := matrix_linear_exists_of_mvpoly_poly_lem_80 b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', h_step_hyp_47170, h_step_hyp_50286⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.artin_galois_eq_lem_4804 h).conj C'.N b' b fun x hx => (h_step_hyp_50286 x hx).symm
      let j : CoreArithmeticValuesNs2 Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.mvpoly_poly_eq_lem_416 γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (h_step_hyp_8892 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have h_mem_hyp_2096 : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').CoreArithmeticNs3758), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (h_step_hyp_8892 b').2 u hu β with h1 | h1
        · exact Or.inl (ArtinGaloisNs1254.artin_galois_mem_lem_892 k _ j (h_mem_hyp_2096 u hu) h1)
        · exact Or.inr (ArtinGaloisNs1254.artin_galois_mem_lem_892 k _ j (by rw [map_inv₀, h_mem_hyp_2096 u hu]) h1)
      · exact ⟨⟨i, (matrix_linear_eq_lem_8968 b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', h_step_hyp_47170, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [h_mem_hyp_2096 u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
