import Proofs.CoreArithmetic.MFinrankLogAbs
import Proofs.CoreArithmetic.MatrixLinearNs2616WittSubspaceWeight
import Proofs.SchemesCurves.MatrixLinearNs1010SubmodulePred4
import Proofs.MatrixLinear.MatrixLinearNs646PrimeEq202
import Proofs.ArtinGalois.PolynomialRingsNs1896MatrixEq1402
import Proofs.CoreArithmetic.PolynomialRingsNs526CoreArithmeticNs1994

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix MvPowerSeries
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 MatrixLinearNs2764 WittSubspaceNs24 IsFinrankEqZeroPred matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 CoreArithmeticNs812 AbelianHeightsNs314 CoreArithmeticNs1252 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44 ConvexMeasureNs58 IsValExistsPred CoprimeValStruct WittSubspaceNs8 MatrixDetStruct4 CoreArithmeticNs912 Frame)
open PolynomialRingsNs1434 (submoduleMatrixDef CoreArithmeticNs3880 MatrixLinearNs2076)
open PolynomialRingsNs1196 (PolynomialRingsChainNs4 IsCoreArithmeticEqPred2142 CoreArithmeticStruct156 WittSubspaceNs764)
section
variable (b b' : ℕ) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644)
def IsCoprimeMemPred8 : Prop := (IsAbsLtPred38 b fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, CoreArithmeticNs286 v C c 1 1 M 0) ∧
  ComplexAnalyticNs18 b fun p v => ∀ M j : ℕ, M.Coprime p → CoreArithmeticNs286 v C c 1 1 M j ∧ ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → CoreArithmeticNs286 v C c p δ M j
def CombinatoricsGraphNs544 : Prop := IsCoprimeMemPred8 b C c 𝔱 ∧ ComplexAnalyticNs18 b fun _ v => CoreArithmeticNs2062 v C c
def SchemesCurvesNs30 (M r : ℕ) : Prop := ComplexAnalyticNs18 b fun _ v => ∀ Δ x, MatrixLinearNs832.PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 D r M) Δ → o.pr x = c → m.ArtinGaloisNs1088 v.V x → CoreArithmeticNs3878 m v.V Δ x
def IsValExistsPred48 : Prop := ComplexAnalyticNs18 b fun p v => ∀ δ x I τ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c → m.WittSubspaceNs42 AlgebraicNumbers x → IsMvpolyPolyPropPred34 m v.V x I τ → ∃ s Φ,
  CoreArithmeticNs3758 m v.V p s δ Φ x I τ ∧ ∀ w, ConvexMeasureNs1494 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.PolynomialRingsNs64 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y → m.ArtinGaloisNs1088 v.V (s • δ • y) ∧ PolynomialRingsNs1660 m v.V Φ (m.Γ ⊓ val_lt_lem_128 δ m.Γ) y
def IsSubmoduleExistsPred92 (M r : ℕ) (U : MatrixLinearNs1520 D.n) : Prop := ∀ x, o.pr x = c → CombinatoricsGraphNs270 m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, PolynomialRingsNs410 b' (ξ i)) ∧ ArtinGaloisJoinNs c o m I U ⊆ Submodule.span ℂ W ∧ ComplexAnalyticNs18 b' fun _ v => (∀ y ∈ D.submoduleAbsDef U c, IsArtinGaloisExistsPred334 v C y) ∧
    ∀ Δ j j', MatrixLinearNs832.PolynomialRingsNs712 o (IsMatrixMemPred4 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j' f' →
      (∀ y I τ, IsMvpolyPolyPropPred34 m v.V y I τ → PolynomialRingsNs1006 v.V (τ f) ∧ PolynomialRingsNs1006 v.V (τ f')) → PolynomialRingsNs2168 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.ArtinGaloisNs1088 v.V y → o.pr y ∈ D.submoduleAbsDef U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, IsMvpolyPolyPropPred34 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
structure Z (R : ℕ) {T : CombinatoricsGraphNs618} {D : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (C : D.LinearRecurrenceNs6) (M : ℕ) (m : T.MatrixLinearNs1644) : Prop extends ArtinGaloisNs846 R o 1 C M m where
  eq : C = S.C D
def IsMatrixLinearEqPred1310 (P : ∀ D : PolynomialRingsNs280, D.LinearRecurrenceNs6 → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → ArtinGaloisNs818 D R → P D C R
def matrixLinearDef_810 (P : ∀ D : PolynomialRingsNs280, IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs1520 D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, CoreArithmeticNs1276 D c 𝔱 R → P D c 𝔱 R
def IsMatrixLinearEqPred1490 (P : ∀ D : PolynomialRingsNs280, D.LinearRecurrenceNs6 → IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs1520 D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → CoreArithmeticNs1276 D c 𝔱 R → P D C c 𝔱 R
def PolynomialRingsNs1444 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def IsMatrixLinearEqPred1658 (P : ∀ (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (_ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, PolynomialRingsNs1156 ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def matrixLinearDef_1202 (P : ∀ (D : PolynomialRingsNs280) (_ : D.LinearRecurrenceNs6) (_ : IsPolynomialRingsEqPred490 D.n ℝ) (_ : MatrixLinearNs1520 D.n) (_ : ℕ) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, CoreArithmeticNs1276 D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def submoduleDef_258 (P : ∀ (D : PolynomialRingsNs280) (_ : MatrixLinearNs1520 D.n) (T : CombinatoricsGraphNs618), ArtinGaloisNs300 T D → T.MatrixLinearNs1644 → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, CoreArithmeticNs1276 D (ArtinGaloisNs300.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → CombinatoricsGraphNs270 m R x → P D 𝔱 T o m x R

def CombinatoricsGraphNs484 : Prop := ∀ (D : PolynomialRingsNs280) M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → ∃ (T : CombinatoricsGraphNs618) (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644), Z S (F R) o (S.C D) M m ∧
  AbelianHeightsNs16.ConvexMeasureNs1494 D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def IsMatrixLinearExistsPred152 : Prop := PolynomialRingsNs1444 S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : ArtinGaloisNs300 T₁ D₁) m₁ α (z : IsPolynomialRingsEqPred490 D.n ℝ), Z S R o₁ C₁ M₁ m₁ → MatrixLinearNs1734 R α → IsArtinGaloisEqPred1018 ℝ R z →
  Top.SchemesCurvesNs922 D₁ D α z → ∃ (T' : CombinatoricsGraphNs618) (m' : T'.MatrixLinearNs1644) (e : Ext m₁ m') (L : MatrixLinearNs2280 T T'), T'.IsCompactAbsExistsPred2 ∧ ArtinGaloisNs2070 m' R ∧ CoreArithmeticNs428 m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = submoduleMatrixMatrixDef_2 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.PolynomialRingsNs64 j f → D₁.ComplexAnalyticNs154 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def matrixMatrixDef_282 : Prop := matrixLinearDef_810 fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ i j, PolynomialRingsNs410 (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : CoreArithmeticNs1920 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ core_arithmetic_le_lem 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def IsPolySeparableInjExistsPred : Prop := ∀ D 𝔱 R, One D 𝔱 → CoreArithmeticNs1276 D D.y₀ 𝔱 R → ∃ ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱, PolynomialRingsNs1156 ρ (F R)
def IsMatrixLinearExistsPred206 : Prop := matrixLinearDef_810 fun _ c 𝔱 R => ∀ U, IsFinrankEqZeroPred c 𝔱 U → ∃ D₁ h_step_hyp_8978 φ z, MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z ∧ CoreArithmeticNs1276 D₁ D₁.y₀ h_step_hyp_8978 (F R) ∧
  MatrixLinearNs1734 (F R) (φ.map Int.cast) ∧ IsArtinGaloisEqPred1018 ℝ (F R) z
def IsValExistsPred30 : Prop := ∀ D R, ArtinGaloisNs818 D R → (∃ c, D.CombinatoricsGraphNs366 c ∧ IsArtinGaloisEqPred1018 ℝ (F R) c) ∧ (Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ 𝔱, CoreArithmeticNs1276 D D.y₀ 𝔱 (F R))
def MatrixLinearNs1772 : Prop := ∀ D R e, ArtinGaloisNs818 D R → MatrixLinearNs826.IsSubmoduleEqZeroPred6 D e → (∀ i j, PolynomialRingsNs410 (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → CoreArithmeticNs1920 D.n ℤ),
  (∀ i, PolynomialRingsNs410 (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (Y i))
def PolynomialRingsNs1888 : Prop := matrixLinearDef_810 fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ MatrixLinearNs646.GeneralPosition c 𝔱 d
def IsMatrixLinearEqPred950 : Prop := MatrixLinearStruct70 fun _ m R => Ab (F R) fun _ V => PolynomialRingsNs526.PolynomialRingsNs1896.CoreArithmeticNs3786 m V
def MatrixLinearNs2598 : Prop := IsMatrixLinearEqPred1310 S fun D C R => ∀ k : ℕ, (∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ CardStruct150 (F R), σ a = a) →
  D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → C.SchemesCurvesNs244 σ x x' u → C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α x) x'' u'' → CoreArithmeticNs2200 u u'' α β → ∀ i j,
    σ (C.θ 3 (mvpoly_poly_eq_lem_4 α x) i / (D.detDef_26 (coeff_deg_sum_mem_lem α) x ^ k * C.θ 3 x j)) = C.θ 3 (mvpoly_poly_eq_lem_4 β x') i / (D.detDef_26 (coeff_deg_sum_mem_lem β) x' ^ k * C.θ 3 x' j)
def combinatoricsGraphDef_78 : Prop := IsMatrixLinearEqPred1310 S fun _ C R => ∀ M, ConvexMeasureSitesNs M R → MatrixLinearNs1586 C M (F R)

def IsMatrixLinearEqPred664 : Prop := IsPolynomialRingsEqPred724 fun _ m R => Ab (F R) fun p V => ArtinGaloisNs636 m V p
def IsMatrixLinearExistsPred532 : Prop := IsMatrixLinearEqPred1310 S fun D C R => Ab (F R) fun p V => ∀ h y, ConvexMeasureNs1604.WittSubspaceNs1056 C y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ IsSumEqZeroPred4 D.n p, ConvexMeasureNs1604.CoreArithmeticNs1252 V C Q s y
def IsValExistsPred90 : Prop := IsMatrixLinearEqPred1310 S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, ConvexMeasureNs1604.PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, ArtinGaloisNs3002 D D q α ∧ ConvexMeasureNs1604.PolynomialRingsNs1632 ⟨V, h⟩ C (mvpoly_poly_eq_lem_4 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (IsArtinGaloisExistsPred334 ⟨V, h⟩ C (mvpoly_poly_eq_lem_4 α y) → IsArtinGaloisExistsPred334 ⟨V, h⟩ C y)
def IsMatrixLinearExistsPred232 : Prop := IsMatrixLinearEqPred1310 S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, ConvexMeasureNs1604.CoreArithmeticNs1252 V C Q s y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y
def IsMatrixLinearLtPred26 : Prop := PolynomialRingsNs1444 S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ CardStruct150 R, σ a = a) → C.SchemesCurvesNs244 σ y y' u → 0 < N →
  ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 N A → m.ConvexMeasureSitesNs A → MatrixLinearNs774 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.polynomial_rings_exists_lem A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.SchemesCurvesNs244 σ (ConvexMeasureNs1604.IsConvexMeasureExistsPred2 o 1 x) (ConvexMeasureNs1604.IsConvexMeasureExistsPred2 o 1 x') v → MatrixLinearNs774 (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.CombinatoricsGraphNs820 σ Φ A x x'
def IsMvpolyPolyValIffPred2 : Prop := PolynomialRingsNs1444 S fun D C M T o m R => (∀ y, D.CombinatoricsGraphNs366 y → IsArtinGaloisEqPred1018 ℝ R y → ∃ x, o.pr x = y ∧ CombinatoricsGraphNs270 m (F R) x) ∧ IsAbsLtPred38 (F R) fun p v => ArtinGaloisNs636 m v.V p ∧
  (∀ x, IsArtinGaloisExistsPred334 v C (o.pr x) ↔ ∃ t : ℂˣ, m.ArtinGaloisNs1088 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → IsMatrixLinearExistsPred618 v o m m.Γ {y | CoreArithmeticNs1252 v C h y}) ∧
  (M = 3 → (∀ y y', CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint v C 3 0 y y' ↔ ∃ i, CoreArithmeticNs812 v C i y ∧ CoreArithmeticNs812 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.PolynomialRingsNs64 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.ArtinGaloisNs1088 v.V x → (CoreArithmeticNs1252 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → m.SchemesCurvesNs856 v.V A → ArtinGaloisNs2378 v C (M * N) j ∧
    (∀ x x', CoreArithmeticNs3762.IsMultiplicativeSpectrumPoint v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.MatrixLinearNs774 v.V A (t • x) (t' • x')) ∧
    ∀ i f, AbelianHeightsNs314 v C (3 * N) i f → IsMatrixLinearExistsPred618 v o m A {y | CoreArithmeticNs812 v C i y ∧ v.V.valuation (f y) = 1}

def ConvexMeasureNs918 : Prop := ∀ D 𝔱 (ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱) M R, ArtinGaloisNs818 D R → PolynomialRingsNs1156 ρ R → ConvexMeasureSitesNs M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* CoreArithmeticNs1920 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, μ g = matrixMatrixDef_106 γ.1) → (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, matrixMatrixDef_106 γ.1 ∈ Set.range μ) →
      CoreArithmeticNs1070 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → ArtinGaloisNs3002 D D d η → η * η' = 1 → Commute η (matrixMatrixDef_106 ρ.ω) →
    WittSubspaceNs24 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def IsExpMonoSuppEventuallyPred : Prop := IsMatrixLinearEqPred1658 S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.IsDiffMatrixExistsPred6 V
def PolynomialRingsNs1868 : Prop := IsMatrixLinearEqPred1658 S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ CombinatoricsGraphNs270 m (F R) x ∧ Ab (F R) fun p V => ArtinGaloisNs636 m V p ∧ m.IsDiffMatrixExistsPred6 V ∧ m.ArtinGaloisNs1088 V x ∧ (∀ σ, CoreArithmeticNs1070 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (ConvexMeasureNs1308 (CardStruct150 (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), SchemesCurvesNs.ConvexMeasureNs1340 r →
      (∀ j, WittSubspaceNs24 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, SchemesCurvesNs.ConvexMeasureNs1988 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) = (r (zmodZmodDef_140 m V j) / r (zmodZmodDef_140 m V l)) ^ p)
def IsPolynomialRingsIffPred : Prop := IsMatrixLinearEqPred1658 S fun _ 𝔱 ρ M T o m R => ComplexAnalyticNs18 (F R) fun r _ => IsAbsLtPred38 (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, MatrixLinearNs832.PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 _ r M) Δ →
  (∀ j, WittSubspaceNs24 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, MatrixLinearNs228.CoreArithmeticNs4008 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, MatrixLinearNs832.ConvexMeasureSitesNs m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def DynamicalSetting : Prop := IsMatrixLinearEqPred1658 S fun D _ _ M _ o m R => ComplexAnalyticNs18 (F R) fun r _ => SchemesCurvesNs30 (F r) D.y₀ o m M r

def IsCoprimeExistsPred16 : Prop := PolynomialRingsNs1444 S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', MatrixLinearNs832.PolynomialRingsNs712 o (IsArtinGaloisExistsPred490 D r N) Δ ∧ MatrixLinearNs832.PolynomialRingsNs712 o (IsMatrixMemPred4 r N U) Δ') ∧ (IsAbsLtPred38 (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, IsMatrixLinearIffPred94 v o (M * N) j A ∧ MatrixLinearNs832.ConvexMeasureSitesNs m A ∧ (j = 0 → N ∈ IsSumEqZeroPred4 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → ArtinGaloisNs3002 D D d (o.mat η) → IsMatrixLinearIffPred94 v o (M * N * d ^ 2) j A' → A' ≤ val_lt_lem_128 η A) ∧
  ∀ c 𝔱, CoreArithmeticNs1276 D c 𝔱 R → IsAbsLtPred38 (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.polynomial_rings_exists_lem A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def IsCoprimeIffPred : Prop := PolynomialRingsNs1444 S fun _ C M T o m R => IsAbsLtPred38 (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.SchemesCurvesNs244 σ y y' u → MatrixLinearNs774 M (u M) 1 → ConvexMeasureNs1594 C o m M σ u Ψ →
  N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → (∀ f, Ψ f ∈ T.polynomial_rings_exists_lem A ↔ f ∈ T.polynomial_rings_exists_lem A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.polynomial_rings_exists_lem A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → CoreArithmeticNs3388 v N j (matrixMatrixDef_106 (u (N * p ^ j)) * o.mat d) (o.mat d' * matrixMatrixDef_106 (u (N * p ^ j)))
def IsPrimeExistsPred160 : Prop := ∀ (D : PolynomialRingsNs280) M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → D.CoreArithmeticNs236 ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : CoreArithmeticNs226 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → ArtinGaloisNs3002 D D (p ^ i) δ → CoreArithmeticNs3762.Eqv p 3 δ 1 → p ≠ 3 → MatrixLinearNs806.CoreArithmeticNs2910 D u u' → (∀ z : CoreArithmeticNs1920 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → MatrixLinearNs774 N (u N * z) (z * u N)) → (∀ N, 0 < N → CoreArithmeticNs3204 v M 1 (N * N₁) 0 δ u → CoreArithmeticNs3762.Eqv p N δ (matrixMatrixDef_106 (u N))) ∧
    ((∀ j, CoreArithmeticNs3204 v M 1 1 j δ u) → ∀ j, MatrixLinearNs2764 v D j δ (matrixMatrixDef_106 (u (p ^ j))))
def IsCoprimeExistsPred6 : Prop := ∀ D 𝔱 R, One D 𝔱 → CoreArithmeticNs1276 D D.y₀ 𝔱 R → ComplexAnalyticNs18 (F R) fun p _ => ∀ u u' j, MatrixLinearNs806.CoreArithmeticNs2910 D u u' → (∀ a ∈ 𝔱, MatrixLinearNs806.PolynomialRingsNs1332 u a a) →
  ∃ (d : ℕ) (θ : CoreArithmeticNs1920 D.n ℚ) (B : CoreArithmeticNs1920 D.n ℤ), d.Coprime p ∧ ArtinGaloisNs3002 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - matrixMatrixDef_106 (u (p ^ j))) = (p ^ j : ℚ) • matrixMatrixDef_106 B
def IsCoprimeMemPred6 : Prop := PolynomialRingsNs1444 S fun D C M _ o m R => IsAbsLtPred38 (F R) fun p v => (∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v C y → IsArtinGaloisExistsPred334 v C (mvpoly_poly_eq_lem_4 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ IsSumEqZeroPred4 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) 0 A → m.SchemesCurvesNs856 v.V A) → ∀ η, ArtinGaloisNs3002 D D d (o.mat η) → CoreArithmeticNs2718 m v.V (.zpowers η)
def IsMatrixLinearEqPred1168 : Prop := ∀ D (C : D.LinearRecurrenceNs6) 𝔱 R, One D 𝔱 → C = S.C D → CoreArithmeticNs1276 D D.y₀ 𝔱 R → IsCoprimeMemPred8 (F R) C D.y₀ 𝔱
def IsMatrixLinearEqPred2014 : Prop := ∀ D (C : D.LinearRecurrenceNs6) 𝔱 R, One D 𝔱 → C = S.C D → CoreArithmeticNs1276 D D.y₀ 𝔱 R → ComplexAnalyticNs18 (F R) fun _ v => CoreArithmeticNs2062 v C D.y₀
def MeasurableAbsStruct : Prop := IsMatrixLinearEqPred1490 S fun _ C c 𝔱 R => CombinatoricsGraphNs544 (F R) C c 𝔱
def IsPrimeLePred38 : Prop := PolynomialRingsNs1444 S fun D C M _ o m R => ∀ c 𝔱 r, CoreArithmeticNs1276 D c 𝔱 R → CombinatoricsGraphNs544 R C c 𝔱 → r.Prime → r ≤ R → SchemesCurvesNs30 R c o m M r → IsValExistsPred48 (F R) c 𝔱 o m
def IsMatrixLinearEqPred400 : Prop := matrixLinearDef_1202 S fun _ C c 𝔱 M _ o m R => ComplexAnalyticNs18 (F R) fun r _ => ∀ U, IsFinrankEqZeroPred c 𝔱 U → IsSubmoduleExistsPred92 r (F r) C c o m M r U
def IsMatrixLinearEqPred458 : Prop := matrixLinearDef_1202 S fun _ _ c _ M _ o m R => ComplexAnalyticNs18 (F R) fun r _ => SchemesCurvesNs30 (F r) c o m M r
def IsCoprimeEqPred : Prop := matrixLinearDef_1202 S fun _ _ _ _ M _ o m R => ComplexAnalyticNs18 (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → IsMatrixLinearIffPred94 v o (M * N) j A → m.SchemesCurvesNs856 v.V A
def AnalyticSubmoduleStruct : Prop := matrixLinearDef_810 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → ComplexAnalyticNs18 (F R) fun r _ => ComplexAnalyticNs18 (F r) fun p v => (ConvexMeasureNs58 v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, IsFinrankEqZeroPred c 𝔱 U → ConvexMeasureNs58 v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.submoduleAbsDef U c, IsArtinGaloisExistsPred334 v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ IsFinrankEqZeroPred c 𝔱 U → IsValExistsPred v (S.C D) r (3 * m) (3 * M) c U
def IsCoprimeMemPred2 : Prop := matrixLinearDef_810 fun D _ _ R => (IsAbsLtPred38 (F R) fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧ ComplexAnalyticNs18 (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → ArtinGaloisNs2378 v (S.C D) (3 * M) j ∧ ArtinGaloisNs1938 v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → ZetaLSeriesNs44 v (S.C D) (S.C D) (3 * M) j d
def IsMatrixLinearExistsPred612 : Prop := matrixLinearDef_1202 S fun _ C c 𝔱 M T o m R => M = 3 → ComplexAnalyticNs18 (F R) fun p v => ∀ s δ Φ x I τ w y, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → CoreArithmeticNs3758 m v.V p s δ Φ x I τ → ConvexMeasureNs1494 m v.V τ w → m.ArtinGaloisNs1088 v.V y → (∀ γ ∈ m.Γ, ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y) →
    m.ArtinGaloisNs1088 v.V (s • δ • γ • y) ∧ PolynomialRingsNs1660 m v.V Φ (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, ArtinGaloisNs2186 m v.V w (m.Γ ⊓ val_lt_lem_128 δ m.Γ) (γ • y) ∧
      CoreArithmeticNs3762.MatrixLinearNs718 v C (o.mat (δ * γ)) (o.pr y)
def IsMatrixLinearExistsPred440 : Prop := matrixLinearDef_810 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (IsAbsLtPred38 (F R) fun p v => ∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
  ComplexAnalyticNs18 (F R) fun r _ => ComplexAnalyticNs18 (F r) fun _ v => ∃ δ, CoprimeValStruct v (S.C D) r (3 * m) c 𝔱 δ

def IsCardExistsPred16 : Prop := ∀ D c 𝔱 M R, CoreArithmeticNs1276 D c 𝔱 R → ConvexMeasureSitesNs M R → ComplexAnalyticNs18 (F R) fun p v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ → δ ∈ submoduleMatrixDef D p M δ ∧
  ∃ S : Finset (CoreArithmeticNs1920 D.n ℚ), S.card < 2 * p ^ matrixLinearDef_510 D.L D.y₀ ∧ ∀ β ∈ submoduleMatrixDef D p M δ, ∃ t ∈ S, t ∈ submoduleMatrixDef D p M δ ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β = t * matrixMatrixDef_106 γ.1
def IsMatrixLinearMemPred92 : Prop := PolynomialRingsNs1444 S fun D _ M T o m R => ∀ c 𝔱, CoreArithmeticNs1276 D c 𝔱 R → ComplexAnalyticNs18 (F R) fun p v => ∀ δ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ submoduleMatrixDef D p M (o.mat δ) ∧ CoreArithmeticNs3880 m.Γ (o.mat ⁻¹' submoduleMatrixDef D p M (o.mat δ)) (2 * p ^ T.n)
def IsAbsExistsPred366 : Prop := PolynomialRingsNs1444 S fun D C M _ o m R => ∀ c 𝔱, CoreArithmeticNs1276 D c 𝔱 R → CombinatoricsGraphNs544 R C c 𝔱 → ComplexAnalyticNs18 (F R) fun p v => ∀ δ η x (d : ℕ), SchemesCurvesNs588 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.WittSubspaceNs42 AlgebraicNumbers x → d.Coprime p → ArtinGaloisNs3002 D D d (o.mat η) → m.ArtinGaloisNs1088 v.V (η • x) → ∃ η', ArtinGaloisNs3002 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ submoduleMatrixDef D p M (o.mat δ) ∧ MatrixLinearNs2076 m v.V p (η • x) (η' • x)
def MatrixLinearStruct122 : Prop := IsMatrixLinearEqPred1490 S fun D C c 𝔱 R => ComplexAnalyticNs18 (F R) fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 δ →
  CoreArithmeticNs3762.Stab v C 1 {β | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, β = matrixMatrixDef_106 γ'.1 * (δ * matrixMatrixDef_106 γ.1)}
def IsMatrixLinearEqPred1208 : Prop := matrixLinearDef_1202 S fun _ C c 𝔱 M T o m R => M = 3 → ComplexAnalyticNs18 (F R) fun p v => ∀ δ x y i, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.ArtinGaloisNs1088 v.V y → MatrixLinearNs2616.PolynomialRingsNs546 m v.V p δ x y → CoreArithmeticNs3762.MatrixLinearNs718 v C (o.mat δ) (o.pr y)
def TensorLiouvilleNs176 : Prop := matrixLinearDef_1202 S fun _ C c 𝔱 M _ o m R => M = 3 → ComplexAnalyticNs18 (F R) fun _ v => ∀ δ, SchemesCurvesNs588 v c 𝔱 (o.mat δ) → PolynomialRingsNs1434.IsPolynomialRingsNeZeroPred18 v C o m δ
def IsArtinGaloisExistsPred476 : Prop := matrixLinearDef_810 fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : CoreArithmeticNs1920 D.n ℚ), d ≤ F R ∧ ArtinGaloisNs3002 D D d δ₀ ∧ mvpoly_poly_eq_lem_4 δ₀ c = c ∧ ∀ p (v : CoreArithmeticNs226 p) m δ, p.Prime → ¬ p ∣ d →
  WittSubspaceNs24 v 𝔱 m (Complex.I • mvpoly_poly_eq_lem_10 c) δ → mvpoly_poly_eq_lem_4 δ c = c ∧ ∀ (s : WittSubspaceNs8) E (k : CoreArithmeticNs1920 s.N v.V), Frame s c E → E * coeff_deg_sum_mem_lem δ₀ = k.map (↑) * E →
    ∃ g : CoreArithmeticNs1920 s.N v.V, (p : ℂ) • (E * coeff_deg_sum_mem_lem δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def IsMvpolyPolyIffPred12 : Prop := submoduleDef_258 S fun D 𝔱 _ o m x R => ∀ ε, PolynomialRingsChainNs4 (S.C D) o m ε → ∀ (s : WittSubspaceNs8) l (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) μ N₀ K
  (𝒢 : Set (MatrixDetStruct4 (S.C D) s K N₀)), IsCoreArithmeticEqPred2142 s H μ → ConvexMeasurePermNs s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : CoreArithmeticNs226 p) r m₀ δ, CoreArithmeticStruct156 (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, CoreArithmeticNs3762.ConvexMeasureNs1988 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, CoreArithmeticNs3762.CombinatoricsGraphStruct30 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def IsMeasurableExistsPred : Prop := submoduleDef_258 S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ IsAbsLtPred38 (F R) fun p v =>
  (∀ M ∈ IsSumEqZeroPred4 D.n p, ArtinGaloisNs1938 v (S.C D) M 0) ∧
    (ConvexMeasureNs1308 (CardStruct150 (F R)) v.V p → ∃ δ, CoprimeValStruct v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ WittSubspaceNs764 o m v.V p δ x)
def MatrixLinearNs2 : Prop := PolynomialRingsNs1444 S fun D C M _ o m R => M = 3 → ∀ s K ε (W : PolynomialRingsNs526.ArtinGaloisNs530 D C s K) ψ l (H : PureShimura.PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) N, PolynomialRingsNs526.CoreArithmeticNs1994 o m ε W ψ → CardStruct150 (F R) ≤ K →
  PolynomialRingsNs526.SchemesCurvesNs588 (PolynomialRingsNs526.ArtinGaloisNs530.SchemesCurvesNs726.act (W := W) (H := H) (N := N)) ∧ PolynomialRingsNs526.SchemesCurvesNs588 (PolynomialRingsNs526.ArtinGaloisNs530.SchemesCurvesNs726.val_lt_lem_294 (W := W) (H := H) (N := N))
def IsDiscrPrimeValExistsPred : Prop := ∀ D R, ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → ∃ c ≤ F R, ∀ y k η, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).SchemesCurvesNs244 σ y y u → MatrixLinearNs774 N (u N) 1

end PureShimuraBounds.M
