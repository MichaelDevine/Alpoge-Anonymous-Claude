import Proofs.PolynomialRings.MixedShimuraBoundsCoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
open PureShimuraBounds (ContainsSpecialLinear PolynomialRingsNs410 IsArtinGaloisEqPred1512 ArtinGaloisNs818)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsCoreArithmeticExistsPred32 : Prop := ∀ (D D' : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → ∃ (E : PolynomialRingsNs280) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), MatrixLinearNs806.MatrixLinearStruct24 e ∧ ArtinGaloisNs818 E (F R)
def IsCoreArithmeticExistsPred296 : Prop := ArtinGaloisNs2186 S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, PolynomialRingsNs410 (F R) z → σ z = z) → ∀ x x', MatrixLinearNs2372.F.ArtinGaloisNs4 (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).SchemesCurvesNs244 σ (a.B.IsMatrixLinearLePred x) (a.B.IsMatrixLinearLePred x') u
def IsCoreArithmeticExistsPred88 : Prop := ∀ g r R, ContainsSpecialLinear R → g + r ≤ R → ∀ (𝔮 𝔫 val_fld_1926 : MatrixLinearNs2372.Lie (g + r)) (𝔲 val_fld_1400 : OptimalSubvarieties.Sub r) T T', OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 𝔲 → OptimalSubvarieties.MatrixLinearNs1842.PolynomialRingsNs2078 val_fld_1400 →
  OptimalSubvarieties.ConvexMeasureNs80 𝔮 𝔫 val_fld_1926 val_fld_1400 → OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ 𝔫 → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T → OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T → T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔫 T → OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 T' → OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T →
  OptimalSubvarieties.MatrixLinearNs466 𝔫 R → OptimalSubvarieties.MatrixLinearNs1842.IsCoreArithmeticExistsPred482 val_fld_1400 R T' →
    ∃ 𝔪, OptimalSubvarieties.ArtinGaloisNs1668 𝔪 T ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ 𝔪 ∧ OptimalSubvarieties.submoduleAbsDef 𝔪 T ⊆ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.tensorLiouvilleDef_70 𝔲 T) T ∧ OptimalSubvarieties.finrankDef_12 𝔫 T < OptimalSubvarieties.finrankDef_12 𝔪 T ∧ OptimalSubvarieties.MatrixLinearNs466 𝔪 (F R)
def IsCoreArithmeticExistsPred354 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → ∀ (U V : MatrixLinearNs1520 D.n) y, D.ArtinGaloisNs1668 U y → D.ArtinGaloisNs1668 V y → D.ArtinGaloisNs1668 (U ⊔ V) y →
  (∃ n ≤ R, D.SchemesCurvesNs30 U n) → (∃ n ≤ R, D.SchemesCurvesNs30 V n) → ∃ n ≤ F R, D.SchemesCurvesNs30 (U ⊔ V) n
structure Sc {g r : ℕ} {B : CoreArithmeticNs3622 g} {E' E₂ : PolynomialRingsNs280} {e' : Fin B.CoreArithmeticNs3580.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 val_fld_1926 : MatrixLinearNs2372.Lie (g + r)) (val_fld_1400 : OptimalSubvarieties.Sub r) (t : IsPolynomialRingsEqPred490 B.E.n ℤ) (b : ℕ) : Prop where
  sl : OptimalSubvarieties.ConvexMeasureNs80 𝔮 l.1 val_fld_1926 val_fld_1400
  core_arithmetic_eq_lem_13896 : ∀ y, B.E.ArtinGaloisNs1668 l.2 y → ∃ y' ∈ B.E.submoduleAbsDef l.2 y, MatrixLinearNs806.MatrixLinearNs946 B.E l.2 t y'
  sz : MatrixLinearNs466 l b
  two : ∃ 𝔥 G, OptimalSubvarieties.MatrixLinearNs466 𝔥 b ∧ (∃ n ≤ b, E₂.SchemesCurvesNs30 G n) ∧ (∀ Y, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 Y ↔ ∃ T T', Y = OptimalSubvarieties.zmodDef_96 T T' ∧ OptimalSubvarieties.ConvexMeasureNs1540 𝔮 T ∧ OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926 T' ∧ T' ∈ OptimalSubvarieties.submoduleAbsDef l.1 T) ∧
    ∀ z z', CoreArithmeticNs6 B (B.up h) e₂ 𝔥 G z z' ↔ OptimalSubvarieties.ConvexMeasureNs1540 𝔮 z.1 ∧ PolynomialRingsNs1906 l val_fld_1926 t z z'
def IsCoreArithmeticExistsPred444 : Prop := ArtinGaloisNs2186 S 6 fun g M a _ R => ∀ (E' E₂ : PolynomialRingsNs280) e' (h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e') e₂, MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → ArtinGaloisNs818 E' R → ArtinGaloisNs818 E₂ R →
  ∀ (l : a.B.L a.r) x, ArtinGaloisNs1668 l x → OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ l.1 → MatrixLinearNs466 l R → ∃ 𝔟 𝔮 val_fld_1926 val_fld_1400, ∃ (val_fld_376 : OptimalSubvarieties.TensorLiouvilleNs16 g a.r M val_fld_1400), ∃ t, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1 ∧ OptimalSubvarieties.subsetEqualIndicator g a.𝔲 ≤ 𝔟 ∧
    OptimalSubvarieties.submoduleAbsDef 𝔟 x.1 = OptimalSubvarieties.submoduleAbsDef l.1 x.1 ∧ ArtinGaloisNs298.ArtinGaloisNs1154 val_fld_376 (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 val_fld_1926 val_fld_1400 t (F R)
def IsMvpolyPolyExistsPred238 : Prop := ArtinGaloisNs2186 S 9 fun g M a f R => ∀ h_step_hyp_2372 (h_step_hyp_48896 : OptimalSubvarieties.TensorLiouvilleNs16 g a.r M h_step_hyp_2372) (B' : CoreArithmeticNs3622 g) (E₂ : PolynomialRingsNs280) e₂ 𝔥 (G : MatrixLinearNs1520 E₂.n), CombinatoricsGraphNs938 ⟨a.r, h_step_hyp_2372, h_step_hyp_48896, B'⟩ R →
  MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → ArtinGaloisNs818 E₂ R → OptimalSubvarieties.MatrixLinearNs466 𝔥 R → (∃ n ≤ R, E₂.SchemesCurvesNs30 G n) → (∀ X, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 X → ∃ T T', X = OptimalSubvarieties.zmodDef_96 T T') →
  IsArtinGaloisEqPred1512 (F R) fun w : (f.coreArithmeticDef_62.κ → ℂ) × (Fin h_step_hyp_48896.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', CoreArithmeticNs6 a.B B' e₂ 𝔥 G z z' ∧
    ConvexMeasureNs1122 (a.θ S z) w.1 ∧ ConvexMeasureNs1122 (MatrixLinearNs1568.θ S ⟨a.r, h_step_hyp_2372, h_step_hyp_48896, B'⟩ z') w.2
def IsCoreArithmeticEqPred1866 : Prop := CoreArithmeticNs3820 (fun F S => IsCoreArithmeticExistsPred32 F ∧ IsPolynomialRingsExistsPred490 F S) IsMvpolyPolyExistsPred238
def IsCoreArithmeticEqPred2838 : Prop := PureShimuraBounds.K.CoreArithmeticNs2176 → CoreArithmeticNs3820 (fun F S => IsCoreArithmeticExistsPred32 F ∧ IsCoreArithmeticExistsPred296 F S ∧ IsCoreArithmeticExistsPred88 F ∧ IsCoreArithmeticExistsPred354 F ∧ IsCoreArithmeticExistsPred444 F S ∧ IsMvpolyPolyExistsPred238 F S ∧ IsIdealPrimeExistsPred32 F S ∧ IsMvpolyPolyExistsPred232 F S) IsPolynomialRingsEqPred1100
end MixedShimuraBounds
