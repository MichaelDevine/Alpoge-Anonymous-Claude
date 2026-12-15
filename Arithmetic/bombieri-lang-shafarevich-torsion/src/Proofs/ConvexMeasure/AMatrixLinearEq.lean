import Proofs.ConvexMeasure.ADynMatrixLinearNs34
import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def IsMatrixLinearEqPred320 (P : ∀ (_ : ArtinGaloisNs1916) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (CoreArithmeticNs226 ι) → ℕ → ∀ C : I → ArtinGaloisNs2926 d, (∀ i, (C i).κ → CoreArithmeticNs226 ι) → Prop) : Prop :=
  ∀ (A : ArtinGaloisNs1916) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (CoreArithmeticNs226 ι)) r (C : I → ArtinGaloisNs2926 d) s, ConvexMeasureNs106 p r → ArtinGaloisNs2186 p C s → (matrix_linear_le_lem_2338 A p C s).NeBot → P A p r C s
def IsMvpolyPolyMatrixEventuallyPred : Prop := IsMatrixLinearEqPred320 fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), ContainsSpecialLinear p (sum_iff_lem_44 (C ∘ f) (fun i => s (f i)) 0) →
  matrix_linear_le_lem_2338 A p (C ∘ f) (fun i => s (f i)) = matrix_linear_le_lem_2338 A p C s
def MatrixLinearNs2462 : Prop := IsMatrixLinearEqPred320 fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, ContainsSpecialLinear p (sum_iff_lem_44 C s 0) → CombinatoricsGraphNs838 (coreArithmeticDef_62 p (sum_iff_lem_44 C s 0)) r δ → ConvexMeasureNs1340 ν c →
  ∃ μ, IsTendstoIdealEqPred A p (matrix_linear_le_lem_2338 A p C s) μ ∧ ∀ᵐ τ ∂A.P, IsCompactAbsExistsPred2 p C s τ ν δ (μ τ)
def IsTendstoEventuallyPred2 : Prop := ConvexMeasureStruct96 fun ι _ p _ => ∀ (A : ArtinGaloisNs1916) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → IsTendstoIdealEqPred A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → CoreArithmeticNs226 ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → IsIdealSumIdealFrequentlyPred A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → IsTendstoIdealEqPred A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (absDef_436 τ a) z) = μ' τ
def IsIdealPrimeSumFrequentlyPred : Prop := ∀ (A : ArtinGaloisNs1916) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → CoreArithmeticNs226 ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime →
  IsIdealCoeffAbsLePred c p → (∃ᶠ y in gen p, A.h (ev (mvpolyPolyIdealDef_66 ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def IsAbsExistsPred366 : Prop := IsMatrixLinearEqPred320 fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (CoreArithmeticNs226 ι)) (μ' : ℕ → MatrixLinearNs1814 ι) (D : ℕ → MatrixLinearNs34 → ℝ≥0∞),
  ContainsSpecialLinear p (sum_iff_lem_44 C s 0) → IsTendstoIdealEqPred A p (matrix_linear_le_lem_2338 A p C s) μ → CoreArithmeticNs140 Sᶜ → (∀ g ∉ p, CoreArithmeticNs140 {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ IsIdealCoeffAbsLePred c (p' n) ∧ (matrix_linear_le_lem_2338 A (p' n) C s).NeBot ∧ IsTendstoIdealEqPred A (p' n) (matrix_linear_le_lem_2338 A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, integrable_integral_eq_of_tendsto_lem (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => integrable_integral_eq_of_tendsto_lem (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def WittSubspaceNs1056 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def IsConvexMeasureNeZeroPred2 : Prop := ∀ (A : ArtinGaloisNs1916) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → ArtinGaloisNs2926 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℂ (y i)) → let CoreArithmeticNs3798 := fun S : Set I => ConvexMeasurePermNs A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, ArtinGaloisNs3042.linear_recurrence_le_lem (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : CoreArithmeticNs226 (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), ConvexMeasurePermNs A C y → ConvexMeasurePermNs A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → ConvexMeasurePermNs A C y → ConvexMeasurePermNs A C z) ∧ (∀ i, ConvexMeasurePermNs A C y ↔ ConvexMeasurePermNs A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, CoreArithmeticNs3798 S → CoreArithmeticNs3798 T → WittSubspaceNs1056 (R (S ∩ T)) (R S) → CoreArithmeticNs3798 (S ∪ T)) ∧ (∀ S T, CoreArithmeticNs3798 S → CoreArithmeticNs3798 T → ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R (S ∪ T)) = ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R S) + ArtinGaloisNs3042.mvpoly_poly_eq_lem_4 ℂ (R T) → CoreArithmeticNs3798 (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (ConvexMeasurePermNs A C y ↔ ∀ i, (C i).CoreArithmeticNs228 (x i))) ∧ (∀ n > 0, J (F n y) = J y → ConvexMeasurePermNs A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → WittSubspaceNs1056 (⋃ i ∈ S, ArtinGaloisNs3042.linear_recurrence_le_lem (z i)) (⋃ i, ArtinGaloisNs3042.linear_recurrence_le_lem (z i)) → CoreArithmeticNs3798 S → ConvexMeasurePermNs A C y
open DynamicalSetting
abbrev combinatoricsGraphDef_36 {M D : ℕ} (θ : PolynomialRingsNs582 ℂ M D) : ArtinGaloisNs2926 D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℂ _), fun _ _ => (bot_le : ⊥ ≤ ArtinGaloisNs3042.polyIdealPrimeDef ℂ _), fun x _ h => θ.prop_fld_1726 x (congrFun h)⟩
def IsAbsLtPred16 (A : ArtinGaloisNs1916) {M D : ℕ} (θ : PolynomialRingsNs582 ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, IsMvpolyPolyEqZeroPred34 {x : Fin (M + 1) → ℂ | complexAnalyticDef_2 A (combinatoricsGraphDef_36 θ) x < ε} S
def IsConvexMeasureLePred74 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → IsArtinGaloisExistsPred286 f Y → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y
def IdealPrimeStruct2 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → CoreArithmeticNs226 ι) (p : Ideal (CoreArithmeticNs226 ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (CoreArithmeticNs226 ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def IsConvexMeasureEventuallyPred16 : Prop := ∀ d (C : ArtinGaloisNs2926 d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : PolynomialRingsNs582 ℂ M (d ^ j), ∀ x ∈ IsMvpolyPolyIdealLePred6 C.J, θ.matrix_linear_exists_lem_20 (x ∘ e) = (ev C.F)^[j] x ∘ e
def ArtinGaloisNs2422 : Prop := ∀ A N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → IsAbsLtPred16 A f Y → IsArtinGaloisExistsPred286 f Y
def IsMatrixLinearEqPred862 : Prop := IsLogHeightFinrankExistsPred4 → submoduleMatrixDef → ArtinGaloisNs2422 → IsConvexMeasureLePred74 → IsArtinGaloisEqPred1882 ∧ PolynomialRingsNs1682

end PolynomialRingsNs2250.A
