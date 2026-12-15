module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart13
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1118

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PolynomialRingsNs1410
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)
  {L : Type} [Field L] [Algebra k L] {ω : PolynomialRingsNs1216 ρ}

theorem mvpoly_poly_ne_zero_lem_8 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) (P : T.ArtinGaloisNs1088 L) :
    ∃ (P' : ω.CoreArithmeticNs62 L) (x : Fin (r + 1) → L), P'.ConvexMeasureNs74 x ∧ T.ConvexMeasureNs74 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.matrix_linear_iff_lem_538 hx
  obtain ⟨P', hP'⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.schemes_curves_mem_lem_198 hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', PolynomialRingsNs738.polynomial_rings_exists_lem_134 T hx⟩

def toCoreArithmeticNs62 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) (P : T.ArtinGaloisNs1088 L) : ω.CoreArithmeticNs62 L :=
  (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose

theorem polynomial_rings_iff_lem_40 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) (P : T.ArtinGaloisNs1088 L)
    (x : Fin (r + 1) → L) : (toCoreArithmeticNs62 T hρ hΛ P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x := by
  obtain ⟨x₀, h1, h2⟩ := (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h1 h
    exact PolynomialRingsNs738.convex_measure_eq_lem_6258 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := PolynomialRingsNs738.polynomial_rings_ne_zero_lem_196 T h2 h
    exact h1.smul hu

theorem bij_prop_lem_30 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) :
    Function.Bijective (toCoreArithmeticNs62 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (mvpoly_poly_ne_zero_lem_8 T hρ hΛ P).choose_spec
    have h3 : (toCoreArithmeticNs62 T hρ hΛ Q).ConvexMeasureNs74 x := hPQ ▸ h1
    exact PolynomialRingsNs738.polynomial_rings_eq_lem_6208 T h2 ((polynomial_rings_iff_lem_40 T hρ hΛ Q x).mp h3)
  · have hrep := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have core_arithmetic_eq_lem_15176 := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 ((hΛ j).mp hj) (by simp [hj']) (core_arithmetic_eq_lem_15176.mvpoly_poly_iff_lem_6 hρ)
    exact ⟨P, PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext ((polynomial_rings_iff_lem_40 T hρ hΛ P _).mpr (PolynomialRingsNs738.polynomial_rings_exists_lem_134 T hP)) core_arithmetic_eq_lem_15176⟩

def polynomialRingsDef_796 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.IsChart b) : T.ArtinGaloisNs1088 L ≃ ω.CoreArithmeticNs62 L :=
  Equiv.ofBijective _ (bij_prop_lem_30 T hρ hΛ)

end PolynomialRingsNs1410

theorem mvpoly_poly_eq_lem_828 : PolynomialRingsNs1410 := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ h_exists_hyp_124
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.value_2 a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, PolynomialRingsNs1216.value_2]
  have h_eq_hyp_8132 := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, h_step_hyp_28838⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.ArtinGaloisNs1088 L ≃ ω.CoreArithmeticNs62 L := fun L _ _ =>
    PolynomialRingsNs1410.polynomialRingsDef_796 T hρ h_eq_hyp_8132
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.ArtinGaloisNs1088 L) x, (E L P).ConvexMeasureNs74 x ↔ T.ConvexMeasureNs74 P x := fun L _ _ P x =>
    PolynomialRingsNs1410.polynomial_rings_iff_lem_40 T hρ h_eq_hyp_8132 P x
  have h_exp_le_hyp_114 : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.CoreArithmeticNs62 L) x, P.ConvexMeasureNs74 x → T.ConvexMeasureNs74 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.ArtinGaloisNs1088 L) (b : Fin (r + 1)) x, T.ConvexMeasureNs74 P x → ω.IsAbelianHeightsEqZeroPred8 b x →
      T.ArtinGaloisNs1958 P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using PolynomialRingsNs1918.polynomial_rings_prop_lem_590 T h ((h_eq_hyp_8132 b).mp hb.1) (by simp [hb.2.1])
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
        simp only [hc]
        exact PolynomialRingsNs738.combinatorics_graph_eq_lem_2070 T h0 ht h_exists_hyp_124 (hat L _ o₁ x (h_exp_le_hyp_114 L P x hP) h₁) (hat L _ o₂ y (h_exp_le_hyp_114 L Q y hQ) h₂)
          (hat L _ artinGaloisDef_346 z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.schemes_curves_exists_lem_120 ((h_eq_hyp_8132 b).mp hx.1) hx.2.1 hx.2.2
    refine PolynomialRingsNs738.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 T h0 h_exists_hyp_124 hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht h_exists_hyp_124 L b x ((h_eq_hyp_8132 b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end Corollaries.LogCotangent
