import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurvesExists
import Proofs.PolynomialRings.ConvexMeasureNs1604MvpolyPolyIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)

structure CoreArithmeticNs1994 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (ε : m.κ ≃ Fin (C.r 3)) (W : ArtinGaloisNs530 D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ PolynomialRingsNs1196.PolynomialRingsChainNs4 C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = SchemesCurvesNs.combinatoricsGraphDef_36 T c
  ev : ∀ x a z, W.PolynomialRingsNs1928 (o.pr x) a z ↔ MatrixLinearNs2048.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  matrixDef_896 : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def IsSubmoduleLtPred2 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} (_ : ArtinGaloisNs300 T D) (m : T.MatrixLinearNs1644) (_ : m.κ ≃ Fin (C.r 3)) (W : ArtinGaloisNs530 D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (N : ℕ), (W.SchemesCurvesNs726 H N → W.SchemesCurvesNs726 H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, CoreArithmeticNs1994 o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def IsAbsIffPred12 : Prop := IsSubmoduleLtPred2 fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.PolynomialRingsNs64 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.artinGaloisDef_822 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.PolynomialRingsNs64 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, ConvexMeasureNs412 M →
    ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.PolynomialRingsNs64 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def CombinatoricsGraphNs6 : Prop := IsSubmoduleLtPred2 fun o m ε W _ _ _ _ F => SchemesCurvesNs588 (F · |>.loc) ∧ SchemesCurvesNs588 (F · |>.den) ∧ SchemesCurvesNs588 (F · |>.pull) ∧ SchemesCurvesNs588 (F · |>.val) ∧ SchemesCurvesNs588 (F · |>.IsAbsPropPred42) ∧
  SchemesCurvesNs588 (F · |>.polynomial_rings_prop_lem_952) ∧ SchemesCurvesNs588 (F · |>.reg) ∧ SchemesCurvesNs588 (F · |>.matrix_linear_nonempty_lem_12) ∧ SchemesCurvesNs588 (F · |>.sep) ∧ SchemesCurvesNs588 (F · |>.free) ∧ SchemesCurvesNs588 (F · |>.norm_integral_eq_of_measurable_lem) ∧ W.PolynomialRingsNs1332 o m ε.symm
def MatrixLinearNs2 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) T (o : ArtinGaloisNs300 T D) m, Is o 1 C 3 m → ∃ K₀ : CoreArithmeticNs2402, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : ArtinGaloisNs530 D C s K) ψ l
  (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) N, CoreArithmeticNs1994 o m ε W ψ → K₀ ≤ K → SchemesCurvesNs588 (SchemesCurvesNs726.act (W := W) (H := H) (N := N)) ∧ SchemesCurvesNs588 (SchemesCurvesNs726.val_lt_lem_294 (W := W) (H := H) (N := N))
def MatrixLinearNs2338 : Prop := IsSubmoduleLtPred2 fun {D _ _ _ _} o m _ W _ _ _ N F => SchemesCurvesNs588 (F · |>.fin) → SchemesCurvesNs588 (F · |>.gen) → SchemesCurvesNs588 (F · |>.mvpoly_poly_tot_deg_exists_lem_44) ∧
  ∀ (V : ValuationSubring ℂ) M A, ConvexMeasureNs412 M → V.valuation N = 1 → ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M A → m.SchemesCurvesNs856 V A → W.SchemesCurvesNs856 V.toSubring M
def MatrixLinearNs224 : Prop := IsSubmoduleLtPred2 fun {D _ _ _ _} o m _ W _ _ H N _ => W.SchemesCurvesNs726 H N → ∀ p (v : CoreArithmeticNs226 p), SchemesCurvesNs.ArtinGaloisNs636 m v.V p → ¬ p ∣ N → SchemesCurvesNs588 (PolynomialRingsNs172.norm_le_of_abs_lem_10 (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → ConvexMeasureNs1604.ConvexMeasureCellNs8 (D' := D) o 1 M A → ConvexMeasureNs412 M → m.SchemesCurvesNs856 v.V A) → SchemesCurvesNs588 (PolynomialRingsNs172.norm_le_of_abs_lem_20 (W := W) (N := N) (v := v)))
def PolynomialRingsNs1828 : Prop := MatrixLinearNs2048.IsPolynomialRingsEqPred1400 fun {T D} o m => ∀ (C : D.LinearRecurrenceNs6) ε, Is o 1 C 3 m → PolynomialRingsNs1196.PolynomialRingsChainNs4 C o m ε → ∀ (N : ℕ) (K₁ : CoreArithmeticNs2402), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : WittSubspaceNs8) (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : CoreArithmeticNs2402) (W : ArtinGaloisNs530 D C s K) (ψ : W.F ≃+* T.F),
    PolynomialRingsNs1196.IsCoreArithmeticEqPred2142 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ CoreArithmeticNs1994 o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.SchemesCurvesNs726 H N₀ → W.SchemesCurvesNs726 H N₀, SchemesCurvesNs588 (F · |>.fin) ∧ SchemesCurvesNs588 (F · |>.gen) ∧ SchemesCurvesNs588 (F · |>.polynomial_rings_iff_lem_290) ∧
        SchemesCurvesNs588 (F · |>.measurableDef_2) ∧ SchemesCurvesNs588 (F · |>.mvpoly_poly_iff_of_prime_lem) ∧ SchemesCurvesNs588 (F · |>.fr) ∧ SchemesCurvesNs588 (F · |>.abs_ne_zero_of_mvpoly_poly_lem_22) ∧ SchemesCurvesNs588 (F · |>.hk)
def IsCoreArithmeticEqPred744 : Prop := ConvexMeasureNs1604.IsMatrixLinearEqPred664 → ConvexMeasureNs1604.IsIdealExistsPred12 → ConvexMeasureNs1604.PolynomialRingsStruct424 → ConvexMeasureNs1604.IsPolynomialRingsIffPred54 → ConvexMeasureNs1604.IsMatrixLinearLtPred26 → SchemesCurvesNs.cardSumZmodDef → MatrixLinearNs832.IsSumIffPred6 → MatrixLinearNs832.IsCoprimeMemPred6 → MatrixLinearNs832.CombinatoricsGraphNs560 → MatrixLinearNs832.matrixMatrixDef_282 → IsSchemesCurvesExistsPred14 → IsTotDegExistsPred8 → IsAbsIffPred12 → CombinatoricsGraphNs6 → MatrixLinearNs2 →
  MatrixLinearNs2338 → MatrixLinearNs224 → PolynomialRingsNs1828 → ∀ S, IsPrimeExistsPred136 S → coreArithmeticDef_2528 S

end PureShimura.PolynomialRingsNs526
