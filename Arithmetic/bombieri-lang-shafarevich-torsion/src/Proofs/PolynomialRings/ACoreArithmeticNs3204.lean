import Proofs.ConvexMeasure.AMatrixLinearNs1734
import Proofs.ArtinGalois.WJoinCoreArithmeticEq
import Proofs.ConvexMeasure.ZConvexMeasureNs106

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter ArtinGaloisNs3042
open WittSubspaceNs368.ConvexMeasureGenNs (PolynomialRingsNs712 cone_2)
def CoreArithmeticNs3204 (τ : MatrixLinearNs34) (S S' : WittSubspaceNs1120 ℂ) (e : S.ι ≃ S'.ι) : Prop := S'.d = S.d ∧ S'.n = S.n ∧ S'.I = (mvpolyPolyIdealDef_84 τ S.I).map (rename e : S.R →ₐ[ℂ] S'.R) ∧
  ∀ i, S'.F (e i) = rename e (absDef_436 τ S.F i)
def IsIdealFrequentlyPred (A : ArtinGaloisNs1916) {ι I : Type} (p : Ideal (CoreArithmeticNs226 ι)) (S : I → WittSubspaceNs1120 ℂ) (s : ∀ i, (S i).ι → CoreArithmeticNs226 ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ x in gen p, ∀ i, ∀ᶠ l in atTop, A.h ((S i).matrix_linear_exists_lem_20^[l] (ev (s i) x)) ≤ ε * (S i).d ^ l
def IsPolynomialRingsExistsPred54 : Prop := ∀ (A : ArtinGaloisNs1916) (W : W.ArtinGaloisJoinNs) (O : W.V) (K : W.F) (m : PolynomialRingsNs2250.W.MatrixLinearNs1644 W.s W.d K), PolynomialRingsNs2250.W.ConvexMeasureNs58 O → PolynomialRingsNs2250.W.IsArtinGaloisEventuallyPred12 (fun _ _ x => A.h x) O m →
  (K = ⊤ → PolynomialRingsNs2250.W.ConvexMeasurePermNs (fun _ _ x => A.h x) O) ∧ ∀ D, PolynomialRingsNs2250.W.IsMvpolyPolyExistsPred54 O m.y D → ∀ n (K' : Fin n → W.F) (m' : ∀ i, PolynomialRingsNs2250.W.MatrixLinearNs1644 W.s W.d (K' i)) (P : ∀ i, (m' i).S.ι → m.S.R),
    (∀ i, (∃ e, ∀ j, (P i j).IsHomogeneous e) ∧ (∃ j, P i j ∉ D) ∧ ∃ c : W.Ω, (m' i).y = c • fun j => aeval m.y (P i j)) → IsIdealFrequentlyPred A D (fun i => (m' i).S) P
def IsPolynomialRingsEqPred212 : Prop := ∀ A : ArtinGaloisNs1916, W.ArtinGaloisNs26 fun _ _ x => A.h x
def IsMvpolyPolyDerivExistsPred24 : Prop := ∀ (A : ArtinGaloisNs1916) (S : WittSubspaceNs1120 ℂ) o r (p : Ideal S.R), S.I ≤ p → Z.CoreArithmeticNs4006 r p o → (∀ a, ∀ b > 0, ⨅ j, S.push^[a + b * j] p = S.I) →
  IsIdealFrequentlyPred A p (fun _ : Unit => S) (fun _ => X) → ∀ᵐ τ ∂A.P, ∀ S' e G, CoreArithmeticNs3204 τ S S' e → PolynomialRingsNs712 S' G → Z.IsIdealSumIdealExistsPred2 S' G (e o) r ((mvpolyPolyIdealDef_84 τ p).map (rename e : S.R →ₐ[ℂ] S'.R))
def IsPolynomialRingsExistsPred16 : Prop := ConvexMeasureStruct96 fun ι _ p r => ∀ (A : ArtinGaloisNs1916) (I : Type) [Fintype I] (S : I → WittSubspaceNs1120 ℂ) (s : ∀ i, (S i).ι → CoreArithmeticNs226 ι) (σ : CoreArithmeticNs226 ι) (i₀ : I), σ ∉ p → (∃ D, ∀ i, ∃ a > 0, (S i).d ^ a = D) →
  (∀ i, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x σ ≠ 0 → ev (s i) x ∈ cone_2 (S i)) → ContainsSpecialLinear p (s i₀) → IsIdealFrequentlyPred A p S s → ∀ᵐ τ ∂A.P, ∀ (S' : I → WittSubspaceNs1120 ℂ) (e : ∀ i, (S i).ι ≃ (S' i).ι)
    (G : ∀ i, ((S' i).ι → ℂ) → ℝ), (∀ i, CoreArithmeticNs3204 τ (S i) (S' i) (e i) ∧ PolynomialRingsNs712 (S' i) (G i)) → let Y := {x ∈ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}
      let u := fun i x => G i (ev (absDef_436 τ (s i)) x ∘ (e i).symm)
      ∀ φ : Fin r → I, ∃ c : NNReal, Z.MatrixLinearSizeNs Y (u ∘ φ) = c • Z.MatrixLinearSizeNs Y fun _ : Fin r => u i₀
def IsPolynomialRingsIffPred6 {N d : ℕ} (f : DynamicalSetting.PolynomialRingsNs582 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) (W : W.ArtinGaloisJoinNs) (O : W.V) (a b : ℕ) (x : Fin (N + 1) → W.Ω) : Prop :=
  0 < b ∧ W.d = d ^ b ∧ PolynomialRingsNs2250.W.core_arithmetic_eq_lem_154 (linear_recurrence_le_lem x) = ⊤ ∧ (∃ c : W.Ω, W.s ∘ x = c • (fun w i => aeval w (f.F i))^[b] x) ∧ PolynomialRingsNs2250.W.ConvexMeasureNs58 O ∧
    ∃ D, PolynomialRingsNs2250.W.IsMvpolyPolyExistsPred54 O x D ∧ ∀ e (P : CoreArithmeticNs226 (Fin (N + 1))), P.IsHomogeneous e → (P ∈ D ↔ ∀ y ∈ f.matrix_linear_exists_lem_20^[a] '' Y, eval y P = 0)
def IsPolynomialRingsExistsPred244 : Prop := ∀ N d (f : DynamicalSetting.PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → DynamicalSetting.SchemesCurvesPointsNs Y → ∃ W O a b x, IsPolynomialRingsIffPred6 f Y W O a b x
def IsPolynomialRingsExistsPred178 {d : ℕ} (W : W.ArtinGaloisJoinNs) (C : ArtinGaloisNs2926 d) (y : C.κ → W.Ω) : Prop := y ≠ 0 ∧ C.J ≤ polyIdealPrimeDef ℂ y ∧ ∃ a b, 0 < a ∧ d ^ a = W.d ^ b ∧ ∃ c : W.Ω, ⇑(W.s ^ b) ∘ y = c • (fun w i => aeval w (C.F i))^[a] y
def IsPolynomialRingsEventuallyPred22 : Prop := ∀ (A : ArtinGaloisNs1916) (W : W.ArtinGaloisJoinNs) (O : W.V) d d' (C : ArtinGaloisNs2926 d) (C' : ArtinGaloisNs2926 d') y y', 2 ≤ d → 2 ≤ d' → PolynomialRingsNs2250.W.ConvexMeasureNs58 O → IsPolynomialRingsExistsPred178 W C y → IsPolynomialRingsExistsPred178 W C' y' → linear_recurrence_le_lem y' ⊆ PolynomialRingsNs2250.W.core_arithmetic_eq_lem_154 (linear_recurrence_le_lem y) →
  ∀ j j' D, y j ≠ 0 → y' j' ≠ 0 → IsMvpolyPolyPropPred34 O (Sum.elim (y · / y j) (y' · / y' j')) D → ∃ c : ℝ, ∀ δ > 0, ∀ᶠ z in gen D, complexAnalyticDef_2 A C' (z ∘ .inr) ≤ c * complexAnalyticDef_2 A C (z ∘ .inl) + δ
def IsTendstoNeZeroPred2 : Prop := ∀ S : WittSubspaceNs1120 ℂ, (∀ x ∈ IsMvpolyPolyIdealLePred6 S.I, ∀ c : ℂ, c • x ∈ IsMvpolyPolyIdealLePred6 S.I) ∧ Set.MapsTo (ev S.F) (IsMvpolyPolyIdealLePred6 S.I) (IsMvpolyPolyIdealLePred6 S.I) ∧ (∀ x ∈ IsMvpolyPolyIdealLePred6 S.I, ev S.F x = 0 → x = 0) ∧
  ∀ G, PolynomialRingsNs712 S G → ∀ x ∈ cone_2 S, G x = matrixLinearDef_1292 S.F S.d x
def IsPolynomialRingsEqPred1098 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsTendstoNeZeroPred2 → IsPolynomialRingsEventuallyPred22 → IsPolynomialRingsExistsPred54
def IsPolynomialRingsLePred206 : Prop := ∀ (A : ArtinGaloisNs1916) N d (f : DynamicalSetting.PolynomialRingsNs582 ℂ N d) Y W O a b x, 2 ≤ d → DynamicalSetting.SchemesCurvesPointsNs Y → IsAbsLtPred16 A f Y → IsPolynomialRingsIffPred6 f Y W O a b x → PolynomialRingsNs2250.W.ConvexMeasurePermNs (fun _ _ x => A.h x) O
def IsPolynomialRingsEqPred972 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsTendstoNeZeroPred2 → IsPolynomialRingsEventuallyPred22 → IsPolynomialRingsLePred206
def IsPolynomialRingsNeZeroPred48 : Prop := IsMatrixLinearEqPred320 fun A _ _ _ _ d p r C s => ∀ δ σ μ, σ ∉ p → (∀ i, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, eval x σ ≠ 0 → ev (s i) x ≠ 0) → ContainsSpecialLinear p (sum_iff_lem_44 C s 0) → CombinatoricsGraphNs838 (coreArithmeticDef_62 p (sum_iff_lem_44 C s 0)) r δ →
  IsTendstoIdealEqPred A p (matrix_linear_le_lem_2338 A p C s) μ → ∀ᵐ τ ∂A.P, let Y := {x ∈ IsMvpolyPolyIdealLePred6 (mvpolyPolyIdealDef_84 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}; let u := fun i z => matrixLinearDef_1292 (absDef_436 τ (C i).F) d (ev (absDef_436 τ (s i)) z)
    Z.ConvexMeasureNs106 r Y ∧ (∀ i, Z.MatrixLinearNs1324 Y (u i)) ∧ (Z.MatrixLinearSizeNs Y fun (_ : Fin r) z => ∑ i, u i z) = δ • μ τ
def IsCardExistsPred114 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → CoreArithmeticNs226 ι) (p : Ideal (CoreArithmeticNs226 ι)) o, ∃ c, ∀ n, IsIdealCoeffAbsLePred c ((Ideal.comap (bind₁ F))^[n] p ⊔ .span {X o - 1})
def IsIdealFrequentlyPred6 : Prop := ∀ (A : ArtinGaloisNs1916) d (C : ArtinGaloisNs2926 d) o r N (p : Ideal (CoreArithmeticNs226 C.κ)), 2 ≤ d → Z.CoreArithmeticNs4006 r p o → Z.CoreArithmeticNs4006 N C.J o → (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ C.F))^[a + b * j] p = C.J) →
  (∀ ε > 0, ∃ᶠ x in gen p, complexAnalyticDef_2 A C x < ε) → ∀ᵐ τ ∂A.P, let G := matrixLinearDef_1292 (absDef_436 τ C.F) d
    let μ := fun r p => (Z.MatrixLinearSizeNs (Z.idealIdealDef (mvpolyPolyIdealDef_84 τ p) o) (fun _ : Fin r => G) Set.univ)⁻¹ • Z.MatrixLinearSizeNs (Z.idealIdealDef (mvpolyPolyIdealDef_84 τ p) o) fun _ : Fin r => G
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ K.IsTendstoIntegralEqPred Set.univ atTop
      (fun M => (φ M : ENNReal)⁻¹ • ∑ n ∈ Finset.range (φ M), (μ r p).map fun x => Z.norm_sum_eq_lem_28 o ((ev (absDef_436 τ C.F))^[n] x)) (μ N C.J)
def IsPolynomialRingsEqPred66 : Prop := IdealClosedMatrixStruct → MatrixLinearNs1186 → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsFinrankExistsPred134 → IsConvexMeasureExistsPred150 → IsConvexMeasureExistsPred56 → MeasurableAbsStruct → MatrixLinearNs2462 → IsTendstoEventuallyPred2 → IsAbsExistsPred366 → IsPolynomialRingsNeZeroPred48 → IsCardExistsPred114 → K.IsMatrixLinearNeZeroPred4 → K.IsMatrixLinearSubsetPred4 → K.IsAnalyticMatrixLogIffPred → IsIdealFrequentlyPred6
def IsPolynomialRingsEqPred682 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IsConvexMeasureIffPred22 → IsTendstoNeZeroPred2 → K.IsMatrixLinearSubsetPred4 → Z.IsIdealEqPred22 → IsIdealFrequentlyPred6 → IsMvpolyPolyDerivExistsPred24
def IsTendstoExistsPred2 : Prop := ∀ d (C : ArtinGaloisNs2926 d), 2 ≤ d → ∀ a > 0, ∃ F : C.κ → CoreArithmeticNs226 C.κ, (∀ k, (F k).IsHomogeneous (d ^ a)) ∧ (∀ τ, ev (absDef_436 τ F) = (ev (absDef_436 τ C.F))^[a]) ∧
  ∀ x ∈ IsMvpolyPolyIdealLePred6 C.J, x ≠ 0 → (∀ τ : MatrixLinearNs34, matrixLinearDef_1292 (absDef_436 τ F) (d ^ a) (τ ∘ x) = matrixLinearDef_1292 (absDef_436 τ C.F) d (τ ∘ x)) ∧
    ∀ A : ArtinGaloisNs1916, Tendsto (fun l => A.h ((ev F)^[l] x) / (d ^ a : ℕ) ^ l) atTop (nhds (complexAnalyticDef_2 A C x))
def IsPolynomialRingsEqPred340 : Prop := IsTendstoExistsPred2 → IsConvexMeasureIffPred22 → IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → submoduleMatrixDef → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred56 → IsMvpolyPolyMatrixEventuallyPred → MatrixLinearNs2462 → IsTendstoNeZeroPred2 → IsPolynomialRingsNeZeroPred48 → K.IsMatrixLinearNeZeroPred4 → K.IsMatrixLinearSubsetPred4 → K.IsAnalyticMatrixLogIffPred → K.IsSumExistsPred136 → Z.IsMeasurableAbsEqZeroPred → IsPolynomialRingsExistsPred16
end PolynomialRingsNs2250.A
