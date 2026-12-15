module
public import Proofs.PolynomialRings.LogCotangentSumEq1816

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

theorem polynomial_rings_eq_lem_3988 : PolynomialRingsNs738 := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.ArtinGaloisNs1088 k)
  obtain ⟨ht, M, c, hhom, h_integral_hyp_2, h_exists_hyp_124⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, h_step_hyp_28838⟩ := hL k r ι ρ T
  let ω : PolynomialRingsNs1216 ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      polynomialRingsDef_106 := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (h_integral_hyp_2 a b)
        simp [logValue, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← PolynomialRingsNs738.sum_eq_of_mvpoly_poly_lem_22 (hhom a b) (h_integral_hyp_2 a b) hb,
          ← PolynomialRingsNs738.sum_eq_of_mvpoly_poly_lem_22 (hhom a b') (h_integral_hyp_2 a b') hb']
        exact PolynomialRingsNs738.core_arithmetic_exists_of_log_surj_lem T hρ hT h_exists_hyp_124 hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.ArtinGaloisNs1088 L ≃ ω.CoreArithmeticNs62 L := fun L _ _ =>
    PolynomialRingsNs738.polynomialRingsDef_796 T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.ArtinGaloisNs1088 L) x, (E L P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x := fun L _ _ P x =>
    PolynomialRingsNs738.polynomial_rings_iff_lem_456 T hρ hΛ hT P x
  have h_exp_le_hyp_114 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.CoreArithmeticNs62 L) x, P.ConvexMeasureNs74 x → T.ConvexMeasureNs74 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.ArtinGaloisNs1088 L) (b : Fin (r + 1)) x, T.ConvexMeasureNs74 P x → ω.IsAbelianHeightsEqZeroPred8 b x →
      T.ArtinGaloisNs1958 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using PolynomialRingsNs1918.polynomial_rings_prop_lem_590 T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.CoreArithmeticNs62 L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.CoreArithmeticNs62 L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.PolynomialRingsNs1508 :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (h_step_hyp_28838 L _ _ x y (h_exp_le_hyp_114 L P x hP) (h_exp_le_hyp_114 L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((h_step_hyp_28838 L _ _ x y (h_exp_le_hyp_114 L P x hP) (h_exp_le_hyp_114 L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ artinGaloisDef_346 hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact PolynomialRingsNs738.combinatorics_graph_eq_lem_2070 T h0 ht h_exists_hyp_124 (hat L _ o₁ x (h_exp_le_hyp_114 L P x hP) h₁) (hat L _ o₂ y (h_exp_le_hyp_114 L Q y hQ) h₂)
          (hat L _ artinGaloisDef_346 z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 (hT b) hx.2.1 hx.2.2
    exact PolynomialRingsNs738.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 T h0 h_exists_hyp_124 hP D hD l
  · exact hC k r ι ρ T o e c h0 ht h_exists_hyp_124 L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries.LogCotangent
