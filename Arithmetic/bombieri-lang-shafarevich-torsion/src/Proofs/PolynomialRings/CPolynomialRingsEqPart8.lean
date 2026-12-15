import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs692PolynomialRings1072
import Proofs.PolynomialRings.PolynomialRingsNs1472MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192 ProjectiveVarieties.E
attribute [local irreducible] IsProdExistsPred14 IsTotDegExistsPred2 IsDerivSumExistsPred2 IsSumExistsPred32 IsAbsExistsPred196 IsSumExistsPred2 ArtinGaloisNs846 artinGaloisDef_1548 artinGaloisDef_934 CoreArithmeticNs1462 WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588 ArtinGaloisNs82

theorem polynomial_rings_eq_lem_344 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1604 → IsPolynomialRingsEqPred1462 → IsPolynomialRingsEqPred896 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred282 := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : ArtinGaloisNs206 := o.toPolynomialRingsStruct382.toArtinGaloisNs206
  have y := artinGaloisDef_1050 K hN
  have s1 : PolynomialRingsNs1072 Γ fun z => (D z).s + 1 := polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1)
  have n1 : PolynomialRingsNs1072 Γ fun z => (D z).n + 1 := polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1)
  have hc : PolynomialRingsNs1072 Γ fun z => (D z).N - ((D z).n + 1) := polynomial_rings_eq_lem_4442 K hN n1
  have matrix_linear_eq_of_matrix_lem_1076 := artinGaloisDef_1050 K s1
  have coreArithmeticDef_1746 := artinGaloisDef_1050 K hT
  have a1 := matrix_linear_eq_lem_6810 K (norm_le_lem_1184 K (IsAbelianHeightsLePred24 1) ha) (norm_le_lem_1184 K n1 hN)
  have sz := (o.val_fld_2000.1 Γ _ coreArithmeticDef_1746).1 (fun z => (D z).y) hy
  have m := polynomial_rings_eq_lem_68 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b IsConvexMeasureExistsPred82 hb => (o.val_fld_2000.1 (Γ.primeDef_258 fun z => Fin ((D z).s + 1)) _ (polynomial_rings_eq_lem_6492 K m y)).2 Z (fun z => (D z.1).G z.2) b IsConvexMeasureExistsPred82 hG hb
  have a2 := polynomial_rings_eq_lem_2910 K matrix_linear_eq_of_matrix_lem_1076 (q (fun _ => Set.univ) (fun z => (D z.1).d) (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K _) (mvpoly_poly_eq_lem_1152 K m hd :)).2.2.1
  have a3 := PolynomialRingsNs1472.polynomial_rings_le_lem_1320 K hk (Φ := fun z e => IsProdExistsPred14 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e matrix_linear_eq_zero_lem_1192 =>
    (o.val_fld_1594 Δ _ (polynomial_rings_eq_lem_6492 K c matrix_linear_eq_of_matrix_lem_1076) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (mvpoly_poly_eq_lem_1152 K c hN :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (mvpoly_poly_eq_lem_1152 K c hc :) (mvpoly_poly_eq_lem_1152 K c hd :) matrix_linear_eq_zero_lem_1192).1
  have g := gt Γ _ matrix_linear_eq_of_matrix_lem_1076 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have polynomial_rings_le_lem_1128 := (g k hn hd ha hk).1
  have polynomial_rings_le_lem_1056 := (g (fun z => (D z).e) hn hd ha he).2
  have polynomial_rings_exists_lem_148 := polynomial_rings_eq_lem_2910 K matrix_linear_eq_of_matrix_lem_1076 (q (fun z => artinGaloisDef_934 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ artinGaloisDef_934 (D z).y}) sz :) (mvpoly_poly_eq_lem_1152 K m he :)).2.1
  have sg := (o.val_fld_536.2 Γ _ matrix_linear_eq_of_matrix_lem_1076 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have coeffSumDef_6 := polynomial_rings_eq_lem_4506 K matrix_linear_eq_of_matrix_lem_1076 (mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_2716 K matrix_linear_eq_of_matrix_lem_1076 hc) (polynomial_rings_eq_lem_2716 K y hc))
  have a7 := polynomial_rings_eq_lem_3548 K y (Φ := fun z l => IsSumExistsPred2 (artinGaloisDef_934 (D z).y) (D z).e (artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.val_fld_536.1 Δ _ (polynomial_rings_eq_lem_6492 K c y)
    have x := p.1 l hl
    exact o.val_fld_2000.2.1 Δ _ (polynomial_rings_eq_lem_6492 K c coeffSumDef_6) (fun b => (D (σ b)).N) (fun b => artinGaloisDef_1548 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (mvpoly_poly_eq_lem_1152 K c hN :)
      (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := fun z => artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => artinGaloisDef_934 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ artinGaloisDef_934 (D z).y}) sz :) (mvpoly_poly_eq_lem_1152 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (mvpoly_poly_eq_lem_1152 K c he :))
  have core_arithmetic_le_lem_6554 := polynomial_rings_exists_lem_116 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, IsSumExistsPred32 (E z) (k z) (D z).y τ ∧ IsAbsExistsPred196 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => convexMeasureDef_152 K (artinGaloisDef_1050 K hp) (Φ := fun b τ => IsSumExistsPred32 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      IsAbsExistsPred196 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := computable_eq_lem_48 K c c'
      have v := polynomial_rings_eq_lem_934 K u (x := fun z => (D z).y) hy
      have p' := mvpoly_poly_eq_lem_1152 K c' hp
      exact matrix_linear_eq_lem_6810 K (ce Θ _ (polynomial_rings_eq_lem_6492 K u coreArithmeticDef_1746) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (mvpoly_poly_eq_lem_1152 K u hE :)
        (mvpoly_poly_eq_lem_1152 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (mvpoly_poly_eq_lem_1152 K u hs :) (mvpoly_poly_eq_lem_1152 K u hN :) (mvpoly_poly_eq_lem_1152 K u hn :) (mvpoly_poly_eq_lem_1152 K u hd :)
        (mvpoly_poly_eq_lem_1152 K u ha :) (mvpoly_poly_eq_lem_1152 K u hb :) (mvpoly_poly_eq_lem_1152 K u he :) (mvpoly_poly_eq_lem_1152 K u hT :) (mvpoly_poly_eq_lem_1152 K u hk :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K u (G := fun z => (D z).G) hG :) v
        (polynomial_rings_eq_lem_934 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact polynomial_rings_eq_lem_78 (IsSubmoduleAbsExistsPred2 K a1 (IsSubmoduleAbsExistsPred2 K a2 (IsSubmoduleAbsExistsPred2 K a3 (IsSubmoduleAbsExistsPred2 K polynomial_rings_le_lem_1128 (IsSubmoduleAbsExistsPred2 K polynomial_rings_le_lem_1056 (IsSubmoduleAbsExistsPred2 K (matrix_linear_eq_lem_6810 K polynomial_rings_exists_lem_148 a7) core_arithmetic_le_lem_6554)))))) fun _ => Iff.rfl
end ProjectiveVarieties.C
