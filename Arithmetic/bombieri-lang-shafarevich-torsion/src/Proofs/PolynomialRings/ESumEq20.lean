import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs2192AbelianHeightsLe

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192

namespace ProjectiveVarieties.E

attribute [local irreducible] IsMatrixCoeffSumExistsPred2 ConvexMeasureNs1152 ArtinGaloisNs2300.CoreArithmeticNs1034 IsArtinGaloisExistsPred86 IsInjSumExistsPred

theorem PolynomialRingsNs850.sum_eq_lem_20 (K : ArtinGaloisNs206) (ge : IsPolynomialRingsEqPred1428) (go : IsPolynomialRingsEqPred1704) (mvpolyPolyDef_182 : IsPolynomialRingsEqPred998) (R : ℕ → Prop)
    (hR : ∀ (Γ : CoreArithmeticNs2664) (b : Γ.α → ℕ), PolynomialRingsNs1072 Γ b → PolynomialRingsNs1076 Γ fun z => R (b z)) (Q : ∀ T p : ℕ, ℕ → ℕ → (Fin T → ℂ) → (Fin p → ℂ) → Prop)
    (hQ : ∀ (Γ : CoreArithmeticNs2664) (T E b p : Γ.α → ℕ) (y : ∀ a, Fin (T a) → ℂ) (τ : ∀ a, Fin (p a) → ℂ), PolynomialRingsNs1072 Γ T → PolynomialRingsNs1072 Γ E → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ p →
      IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ τ → PolynomialRingsNs1076 Γ fun a => Q (T a) (p a) (E a) (b a) (y a) (τ a)) :
    IsPolynomialRingsEqPred178 fun D k E => 0 < D.a ∧ R D.b → D.CoreArithmeticNs1034 k → IsMatrixCoeffSumExistsPred2 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e (idealMatrixDetDef D.G) →
      ∃ p ≤ k, ∃ τ : Fin p → ℂ, Q D.T p E k D.y τ ∧ ConvexMeasureNs1152 k (idealMatrixDetDef D.G) D.y τ := by
  intro Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have h1 : PolynomialRingsNs1076 Γ fun z => 0 < (D z).a ∧ R (D z).b := matrix_linear_eq_lem_6810 K (norm_le_lem_1184 K (IsAbelianHeightsLePred24 1) ha) (hR Γ _ hb)
  have h2 := ge Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have h3 := go Γ D (fun z => (D z).N - ((D z).n + 1)) hs hN hn hd ha hb he hT (polynomial_rings_eq_lem_4442 K hN (polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1))) hG hy hg
  have h5 : ∀ (Θ : CoreArithmeticNs2664) (σ : Θ.α → Γ.α), ArtinGaloisNs82 Γ Θ σ → ∀ (p : Θ.α → ℕ) (τ : ∀ c, Fin (p c) → ℂ), PolynomialRingsNs1072 Θ p → IsPolynomialRingsEqPred490 Θ τ → PolynomialRingsNs1076 Θ fun c =>
      Q (D (σ c)).T (p c) (E (σ c)) (k (σ c)) (D (σ c)).y (τ c) ∧ ConvexMeasureNs1152 (k (σ c)) (idealMatrixDetDef (D (σ c)).G) (D (σ c)).y (τ c) := by
    intro Θ σ m p τ hp hτ
    have m' : ArtinGaloisNs82 (Γ.primeDef_258 fun z => Fin ((D z).s + 1)) (Θ.primeDef_258 fun c => Fin ((D (σ c)).s + 1)) fun b => ⟨σ b.1, b.2⟩ :=
      ((K.mor Γ fun z => Fin ((D z).s + 1)).2.2.2.2.2 _ _ (computable_eq_lem_48 K m (polynomial_rings_eq_lem_68 K Θ fun c => Fin ((D (σ c)).s + 1)))).2.1 _
        (polynomial_rings_eq_lem_96 K Θ fun c => Fin ((D (σ c)).s + 1))
    have g1 : CombinatoricsGraphNs812 Θ fun c => (D (σ c)).G := (polynomial_rings_eq_lem_3520 K m' hG :)
    have g2 : IsPolynomialRingsEqPred490 Θ fun c => (D (σ c)).y := (polynomial_rings_eq_lem_934 K m hy :)
    have coreArithmeticDef_2204 : IsPolynomialRingsEqPred490 Θ fun c (u : Fin (D (σ c)).N × Fin (D (σ c)).N) => (D (σ c)).g u.1 u.2 := (polynomial_rings_eq_lem_934 K m hg :)
    exact matrix_linear_eq_lem_6810 K (hQ Θ _ _ _ p _ τ (mvpoly_poly_eq_lem_1152 K m hT) (mvpoly_poly_eq_lem_1152 K m hE) (mvpoly_poly_eq_lem_1152 K m hk) hp g2 hτ)
      (mvpolyPolyDef_182 Θ (fun c => D (σ c)) (fun c => k (σ c)) (mvpoly_poly_eq_lem_1152 K m hs) (mvpoly_poly_eq_lem_1152 K m hN) (mvpoly_poly_eq_lem_1152 K m hn) (mvpoly_poly_eq_lem_1152 K m hd) (mvpoly_poly_eq_lem_1152 K m ha) (mvpoly_poly_eq_lem_1152 K m hb)
        (mvpoly_poly_eq_lem_1152 K m he) (mvpoly_poly_eq_lem_1152 K m hT) (mvpoly_poly_eq_lem_1152 K m hk) g1 g2 coreArithmeticDef_2204 p τ hp hτ)
  have h4 : PolynomialRingsNs1076 Γ fun z => ∃ p ≤ k z, ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ ConvexMeasureNs1152 (k z) (idealMatrixDetDef (D z).G) (D z).y τ :=
    polynomial_rings_exists_lem_116 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, Q (D z).T p (E z) (k z) (D z).y τ ∧ ConvexMeasureNs1152 (k z) (idealMatrixDetDef (D z).G) (D z).y τ)
      fun Δ σ m p hp => convexMeasureDef_152 K (artinGaloisDef_1050 K hp) (Φ := fun b τ => Q (D (σ b)).T (p b) (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
        ConvexMeasureNs1152 (k (σ b)) (idealMatrixDetDef (D (σ b)).G) (D (σ b)).y τ) fun Θ σ' m' τ hτ =>
          h5 Θ (fun c => σ (σ' c)) (computable_eq_lem_48 K m m') (fun c => p (σ' c)) τ (mvpoly_poly_eq_lem_1152 K m' hp) hτ
  exact IsSubmoduleAbsExistsPred2 K h1 (IsSubmoduleAbsExistsPred2 K h2 (IsSubmoduleAbsExistsPred2 K h3 h4))

theorem polynomial_rings_eq_zero_lem_152 : PolynomialRingsStruct382 → IsPolynomialRingsEqPred1428 → IsPolynomialRingsEqPred1704 → IsPolynomialRingsEqPred998 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred30 ∧ (IsPolynomialRingsEqPred108 → IsPolynomialRingsEqPred178 IsAbelianHeightsExistsPred236) := fun f ge go mvpolyPolyDef_182 =>
  ⟨PolynomialRingsNs850.sum_eq_lem_20 f.toArtinGaloisNs206 ge go mvpolyPolyDef_182 (· = 0) (fun _ _ h => polynomial_rings_eq_lem_78 (norm_le_lem_1184 f.toArtinGaloisNs206 h (IsAbelianHeightsLePred24 0)) fun _ => Nat.le_zero.symm)
      (fun _ _ E k y τ => IsArtinGaloisExistsPred86 E k y τ) fun Γ _ E b p y τ hT => f.val_fld_4170 Γ _ (artinGaloisDef_1050 f.toArtinGaloisNs206 hT) E b p y τ,
    fun t => PolynomialRingsNs850.sum_eq_lem_20 f.toArtinGaloisNs206 ge go mvpolyPolyDef_182 (0 < ·) (fun _ _ h => norm_le_lem_1184 f.toArtinGaloisNs206 (IsAbelianHeightsLePred24 1) h)
      (fun _ _ E k y τ => IsInjSumExistsPred E k y τ) fun Γ _ E b p y τ hT => t Γ _ (artinGaloisDef_1050 f.toArtinGaloisNs206 hT) E b p y τ⟩

end ProjectiveVarieties.E
