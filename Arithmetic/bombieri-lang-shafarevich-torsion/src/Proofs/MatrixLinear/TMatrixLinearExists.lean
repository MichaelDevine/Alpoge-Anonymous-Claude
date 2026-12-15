import Proofs.MatrixLinear.AHomCoreArithmeticNs2110
import Proofs.ConvexMeasure.AMatrixLinearNs1734
import Proofs.ConvexMeasure.ZConvexMeasureNs106

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.T
open MvPolynomial MeasureTheory Filter Topology Classical DynamicalSetting PolynomialRingsNs2250.A IntermediateField
open ArtinGaloisNs3042 (polyIdealPrimeDef mvpoly_poly_eq_lem_4 linear_recurrence_le_lem)
open Complex (exp I)
open Module (finrank)
open scoped ComplexOrder

def IsMatrixLinearExistsPred430 : Prop := ∀ A : ArtinGaloisNs1916, (∀ a : ℂ, a ≠ 0 → (A.h ![1, a] = 0 ↔ IsOfFinOrder a)) ∧ (∀ (J : Type) [Fintype J] (μ : J → Type) [∀ i, Fintype (μ i)] (x : ∀ i, μ i → ℂ),
    (∀ i, x i ≠ 0) → A.h (fun k : ∀ i, μ i => ∏ i, x i (k i)) = ∑ i, A.h (x i)) ∧
  (∀ (κ : Type) [Fintype κ] (x ζ : κ → ℂ), (∀ k, IsOfFinOrder (ζ k)) → A.h (ζ * x) = A.h x) ∧ ∀ d (C : ArtinGaloisNs2926 d), 2 ≤ d → ∀ x ∈ IsMvpolyPolyIdealLePred6 C.J, x ≠ 0 →
    Tendsto (fun l => A.h ((ev C.F)^[l] x) / d ^ l) atTop (𝓝 (complexAnalyticDef_2 A C x)) ∧ 0 ≤ complexAnalyticDef_2 A C x ∧ complexAnalyticDef_2 A C (ev C.F x) = d * complexAnalyticDef_2 A C x ∧ ∀ c : ℂ, c ≠ 0 → complexAnalyticDef_2 A C (c • x) = complexAnalyticDef_2 A C x
def IsLogPrimeCardNeZeroPred : Prop := ∀ (A : ConvexMeasureDynNs2) (κ : Type) [Fintype κ] (a : κ → ℂ) (p : ℕ), p.Prime → ∑ k, a k = 0 → ∑ k, a k ^ p ≠ 0 →
  Real.log p ≤ Real.log (Fintype.card κ) + p * A.h a
def ArtinGaloisStruct596 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) N (t : Fin N → CoreArithmeticNs226 ι) (Q : ℕ), p.IsPrime → (∀ i, t i ∉ p) → (∀ j, ¬ CoreArithmeticNs146 (t ^ (1 + Q * j)) (IsMvpolyPolyIdealLePred6 p)) →
  ∃ i i', i ≠ i' ∧ ∃ c : ℂ, t i ^ Q - C c * t i' ^ Q ∈ p
def SumStruct4 : Prop := ∀ (A : ArtinGaloisNs1916) (ι : Type) [Fintype ι] (p : Ideal (CoreArithmeticNs226 ι)) N (t : Fin N → CoreArithmeticNs226 ι), p.IsPrime → (∀ i, t i ∉ p) → ¬ CoreArithmeticNs146 t (IsMvpolyPolyIdealLePred6 p) →
  (∀ ε > 0, ∃ᶠ x in gen p, A.h (ev t x) < ε) → ∃ i i', i ≠ i' ∧ ∃ n > 0, t i ^ n - t i' ^ n ∈ p
def IsPolynomialRingsEqPred932 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → IsMatrixLinearExistsPred430 → IsLogPrimeCardNeZeroPred → ArtinGaloisStruct596 → SumStruct4
def IsProdFrequentlyPred : Prop := ∀ (A : ArtinGaloisNs1916) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → CoreArithmeticNs226 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (polyIdealPrimeDef ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ¬ AlgebraicIndependent ℂ (fun k => aeval y (a k) / aeval y (b k)) → ∃ n : κ → ℤ, n ≠ 0 ∧ ∏ k, (aeval y (a k) / aeval y (b k)) ^ n k = 1
def IsMatrixLinearEqPred266 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → IsMatrixLinearExistsPred430 → SumStruct4 → IsProdFrequentlyPred
def IsMatrixLinearEqPred1708 : Prop := IsProdFrequentlyPred → IsFinrankSubmoduleCardFrequentlyPred

def IsPolynomialRingsIffPred : Prop := (∀ (ι : Type) [Fintype ι], (∀ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime → (∃ r, ConvexMeasureNs106 p r) ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), polyIdealPrimeDef ℂ y = p ∧ adjoin ℂ (Set.range y) = ⊤) ∧
    (∀ (p q : Ideal (CoreArithmeticNs226 ι)) r r', ConvexMeasureNs106 p r → ConvexMeasureNs106 q r' → p ≤ q → r ≤ r' → p = q) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (r : ℕ), ConvexMeasureNs106 (polyIdealPrimeDef ℂ y) r ↔ mvpoly_poly_eq_lem_4 ℂ (Set.range y) = r) ∧
  ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (S T : Set Ω), (WittSubspaceNs1056 S T → mvpoly_poly_eq_lem_4 ℂ T ≤ mvpoly_poly_eq_lem_4 ℂ S) ∧ mvpoly_poly_eq_lem_4 ℂ (S ∪ T) ≤ mvpoly_poly_eq_lem_4 ℂ S + mvpoly_poly_eq_lem_4 ℂ T ∧ (∀ U, WittSubspaceNs1056 S T → WittSubspaceNs1056 (S ∪ T) U → WittSubspaceNs1056 S U) ∧
    ∀ (ι : Type) [Fintype ι] (y : ι → Ω), (AlgebraicIndependent (adjoin ℂ S) y → mvpoly_poly_eq_lem_4 ℂ (S ∪ Set.range y) = mvpoly_poly_eq_lem_4 ℂ S + Fintype.card ι) ∧
      ∃ J : Finset ι, AlgebraicIndependent (adjoin ℂ S) (fun j : J => y j) ∧ WittSubspaceNs1056 (S ∪ y '' J) (Set.range y)
def AbsStruct34 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → CoreArithmeticNs226 ι) (f g : CoreArithmeticNs226 ι), aeval y g ≠ 0 → ∀ U ∈ gen (polyIdealPrimeDef ℂ y),
  (∀ a, ((fun x => eval x f / eval x g) '' {x ∈ U | ev s x = a}).Finite) → WittSubspaceNs1056 (Set.range fun k => aeval y (s k)) {aeval y f / aeval y g}
def PolySeparableInjStruct : Prop := ∀ (A : ArtinGaloisNs1916) (ι κ : Type) [Fintype ι] [Fintype κ] (J : Ideal (CoreArithmeticNs226 ι)) (s : κ → CoreArithmeticNs226 ι) o, s o = 1 → (∀ a, {x ∈ IsMvpolyPolyIdealLePred6 J | ev s x = a}.Finite) →
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ IsMvpolyPolyIdealLePred6 J, A.h (ev (mvpolyPolyIdealDef_66 ι) x) ≤ c * A.h (ev s x) + c
def IsMatrixLinearEqPred1582 : Prop := IdealClosedMatrixStruct → IsIntegrableMatrixLogNeZeroPred → ComplexAnalyticNs108 → IdealFinrankPrimeStruct → IsConvexMeasureExistsPred150 → IsMatrixLinearExistsPred430 → IsPolynomialRingsIffPred → AbsStruct34 → PolySeparableInjStruct
def IdealFinrankAnalyticStruct : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] (γ : E → ι → ℂ),
  (∀ D, IsOpen D → IsConnected D → AnalyticOnNhd ℂ γ D → ∃ p : Ideal (CoreArithmeticNs226 ι), p.IsPrime ∧ ∀ P, P ∈ p ↔ ∀ z ∈ D, eval (γ z) P = 0) ∧
  ∀ p r z, ConvexMeasureNs106 p r → AnalyticAt ℂ γ z → (∀ᶠ u in 𝓝 z, γ u ∈ IsMvpolyPolyIdealLePred6 p) → finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap) ≤ r
def IsNormIdealExistsPred {ι κ κ' : Type} [Fintype κ] [Fintype κ'] (p : Ideal (CoreArithmeticNs226 ι)) (α : κ → CoreArithmeticNs226 ι) (β : κ' → CoreArithmeticNs226 ι) : Prop := ∃ c : ℝ, ∀ x ∈ IsMvpolyPolyIdealLePred6 p, ‖ev α x‖ ≤ c * ‖ev β x‖
def IsPolynomialRingsIffPred22 : Prop := ∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (CoreArithmeticNs226 ι)) (α : κ → CoreArithmeticNs226 ι) (β : κ' → CoreArithmeticNs226 ι), p.IsPrime →
  (∀ T ∈ gen p, IsMvpolyPolyIdealLePred6 p ⊆ closure T) ∧ ∀ τ, IsNormIdealExistsPred p α β ↔ IsNormIdealExistsPred (mvpolyPolyIdealDef_84 τ p) (absDef_436 τ α) (absDef_436 τ β)
def IsIdealExpNormEventuallyPred : Prop := ∀ (A : ArtinGaloisNs1916) (ι : Type) [Fintype ι] n (p : Ideal (CoreArithmeticNs226 ι)) 𝓕 μ (α β : ℕ → Fin n → CoreArithmeticNs226 ι) (c : ℝ), 𝓕 ≤ gen p → 𝓕.NeBot → IsTendstoIdealEqPred A p 𝓕 μ →
  (∀ l, (∃ k, β l k ∉ p) ∧ ∀ᶠ y in 𝓕, A.h (ev (Sum.elim (α l) (β l)) y) ≤ c) → ∀ᵐ τ ∂A.P, ∀ᵐ z ∂μ τ, (∀ l, ev (absDef_436 τ (β l)) z ≠ 0) ∧
    ∀ᶠ l : ℕ in atTop, ‖ev (absDef_436 τ (α l)) z‖ ≤ Real.exp (l ^ 2) * ‖ev (absDef_436 τ (β l)) z‖
def PolyNatDegStruct8 : Prop := ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (a : κ → Ω) (f : Ω), WittSubspaceNs1056 (Set.range a) {f} → ∃ χ : Polynomial (CoreArithmeticNs226 κ), 0 < χ.natDegree ∧
  χ.eval₂ (aeval a : CoreArithmeticNs226 κ →ₐ[ℂ] Ω) f = 0 ∧ ∀ T ∈ gen (polyIdealPrimeDef ℂ fun o : Option κ => o.elim f a), ∀ᶠ x in gen (polyIdealPrimeDef ℂ a), eval x χ.leadingCoeff ≠ 0 ∧
    ∀ s, χ.eval₂ (eval x) s = 0 → (fun o : Option κ => o.elim s x) ∈ T
def IsMatrixLinearExistsPred550 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] (w : J → Ω), IsTranscendenceBasis K w →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra K Ω') (σ : N → Ω →ₐ[K] Ω'), AlgebraicIndependent K fun k : N × J => σ k.1 (w k.2)
def IsProdEqPred12 : Prop := ∀ (K Ω J N : Type) [Field K] [Field Ω] [Algebra K Ω] [Fintype N] (w : N × J → Ω) (f : N → Ω), AlgebraicIndependent K w →
  (∀ i, IsAlgebraic (adjoin K (Set.range fun j => w (i, j))) (f i)) → ∏ i, f i = 1 → ∀ i, IsAlgebraic K (f i)

def IsPolynomialRingsExistsPred436 : Prop := Z.ConvexMeasureStruct96 fun k Y => ∀ O, IsOpen O → (O ∩ Y).Nonempty → ∃ (c : Fin k → ℂ) (e : ℝ) (γ : _), 0 < e ∧ Set.MapsTo γ (Metric.ball c e) O ∧
  ∀ D ⊆ Metric.ball c e, IsOpen D → IsConnected D → Z.CoreArithmeticNs812 Y D γ
def ArtinGaloisRelNs : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), CoreArithmeticNs2110 q → (∀ v ≠ 0, 0 < derivDef_60 q v) → K.MatrixLinearNs812 Set.univ q ∧ ∃ h : Matrix (Fin g) (Fin g) ℂ, h.PosDef ∧ ∀ z, K.core_arithmetic_eq_of_matrix_lem_476 q z = h
def IsMatrixExistsPred44 : Prop := K.CoreArithmeticNs186 fun κ _ _ => ∀ M N : Matrix κ κ ℂ, M.PosDef → 0 < K.coreArithmeticDef_1216 (fun _ => M) ∧ ∃ c : ℝ, ∀ b : ℕ, K.coreArithmeticDef_1216 (fun _ => M + (b : ℂ) • N) ≤ c * (b + 1) ^ N.rank
def IsDiffNormExistsPred : Prop := ∀ (η δ ε : ℂ → ℂ) (c : ℝ), Differentiable ℂ η → Differentiable ℂ δ → Differentiable ℂ ε → ε ≠ 0 → (∀ s, ε s ≠ 0 → ‖η s‖ ≤ c * ‖δ s‖) → ∃ a : ℂ, η = a • δ
def IsMvpolyPolyExistsPred142 : Prop := ∀ g (L : Submodule ℂ (Fin g → ℂ)) z₀ (δ : (Fin g → ℂ) → ℂ) N (η : ℕ → (Fin g → ℂ) → ℂ) k (c : ℝ), 0 < N → Differentiable ℂ δ → (∀ i, Differentiable ℂ (η i)) →
  CoreArithmeticNs2110 k → (∀ z, k (I • z) = k z) → let R := fun v (F : ℂ) => ∑ i ∈ Finset.range (N + 1), η i (z₀ + v) * F ^ i = 0
  (∀ v ∈ L, δ (z₀ + v) ≠ 0 → η N (z₀ + v) ≠ 0 ∧ ∀ F, R v F → F ≠ 0 ∧ |Real.log ‖F‖ - k (z₀ + v)| ≤ c) →
    ∃ (h : (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite ∧ ∀ v ∈ L, δ (z₀ + v) ≠ 0 → ∀ F, R v F → F * exp (-h v) ∈ G
def IsComplexAnalyticEqPred74 : Prop := IsDiffNormExistsPred → IsMvpolyPolyExistsPred142
def IsMatrixLinearEqPred1328 : Prop := ∀ (E F ι κ : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] [Fintype κ]
  (b : Module.Basis ι ℝ E) (b' : Module.Basis κ ℝ F) (φ : E →ₗ[ℝ] E) (φ' : F →ₗ[ℝ] F) (R : Set (E × F)), let Λ := Submodule.span ℤ (Set.range b); let Λ' := Submodule.span ℤ (Set.range b')
  IsClosed R → (∀ p, ∃ w, ∀ w', (p, w') ∈ R ↔ w' - w ∈ Λ') → (∀ l ∈ Λ, φ l ∈ Λ ∧ ∀ x ∈ R, (x.1 + l, x.2) ∈ R) → (∀ x ∈ R, (φ x.1, φ' x.2) ∈ R) →
  (∀ v, Bornology.IsBounded (Set.range (φ'^[·] v)) → v = 0) → ∃ (T : E →ₗ[ℝ] F) (o : F), ∀ p, (p, T p + o) ∈ R
def FinrankMeasurableSubmoduleStruct : Prop := ∀ g (Λ : Submodule ℤ (Fin g → ℂ)) (L : Submodule ℂ (Fin g → ℂ)) (ω : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ), (∀ v w, ω (I • v) (I • w) = ω v w) →
  (∀ v ≠ 0, ω v (I • v) ≠ 0) → (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, ω l l' = n) → L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ Λ) →
    ∃ (e : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) (N : ℕ), 0 < N ∧ (∀ l ∈ Λ, e l ∈ Λ) ∧ (∀ v ∈ L, e v = 0) ∧ ∀ z, e z - (N : ℂ) • z ∈ L
def IsFinrankSubmoduleCardIffPred : Prop := ∀ g t (L : Submodule ℂ (Fin g → ℂ)) (J : Finset (Fin t)) (n : Fin t → Fin t → ℤ) (h : Fin t → (Fin g → ℂ) →ₗ[ℂ] ℂ) (G : Set ℂ), G.Finite →
  (∀ k ∉ J, n k k ≠ 0 ∧ ∀ j ∉ J, j ≠ k → n k j = 0) → ∃ (T : ((Fin g → ℂ) × (Fin t → ℂ)) →ₗ[ℂ] Fin t → ℂ) (Γ : Set (Fin t → ℂ)) (L' : Submodule ℂ ((Fin g → ℂ) × (Fin t → ℂ))),
    Γ.Countable ∧ finrank ℂ L' = finrank ℂ L + J.card ∧ (∀ p, p ∈ L' ↔ p.1 ∈ L ∧ ∃ u, p.2 = T (p.1, u)) ∧ (∀ p, ∀ j ∈ J, T p j = p.2 j) ∧
    ∀ v (u u' : Fin t → ℂ), (∀ j ∈ J, u' j = u j) → (∀ k ∉ J, exp (∑ j, n k j * u' j - h k v) ∈ G) → u' - T (v, u) ∈ Γ

section
variable {ι κ Ω : Type} [Field Ω] [Algebra ℂ Ω]
def polynomial_rings_eq_lem_4420 (x : ι → Ω) : Ideal (CoreArithmeticNs226 ι) := ⨅ a : Ω, polyIdealPrimeDef ℂ (a • x)
def idealDef_142 (x : ι → Ω) (c : κ → Ω) : Ideal (CoreArithmeticNs226 (ι ⊕ κ)) := ⨅ (a : Ω) (b : Ω), polyIdealPrimeDef ℂ (Sum.elim (a • x) (b • c))
def IsPolynomialRingsNeZeroPred2 (x : ι → Ω) : Set (ι → ℂ) := {y ∈ IsMvpolyPolyIdealLePred6 (polynomial_rings_eq_lem_4420 x) | y ≠ 0}
def MatrixLinearNs380 (x : ι → Ω) (c : κ → Ω) : Set (ι ⊕ κ → ℂ) := {y ∈ IsMvpolyPolyIdealLePred6 (idealDef_142 x c) | y ∘ Sum.inl ≠ 0 ∧ y ∘ Sum.inr ≠ 0}
def mvpoly_poly_tot_deg_ne_zero_lem (F : ι → CoreArithmeticNs226 ι) (n : ℕ) (x : ι → Ω) : ι → Ω := (fun w i => aeval w (F i))^[n] x
def co (T : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ x ∈ T, ∃ c : ℂ, c ≠ 0 ∧ y = c • x}
end
def IsArtinGaloisEqPred2076 (P : ∀ {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω], (ι → Ω) → (κ → Ω) → Prop) : Prop :=
  ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (c : κ → Ω), x ≠ 0 → c ≠ 0 → P x c
def IsMatrixLinearIffPred104 : Prop := IsArtinGaloisEqPred2076 fun {_ _ Ω _ _ _ _} x c => (∀ P, P ∈ idealDef_142 x c ↔ ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → aeval (Sum.elim (a • x) (b • c)) P = 0) ∧
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra ℂ Ω') (e : Ω →ₐ[ℂ] Ω') (a b : Ω'), a ≠ 0 ∧ b ≠ 0 ∧ polyIdealPrimeDef ℂ (Sum.elim (a • e ∘ x) (b • e ∘ c)) = idealDef_142 x c ∧ polyIdealPrimeDef ℂ (a • e ∘ x) = polynomial_rings_eq_lem_4420 x ∧ polyIdealPrimeDef ℂ (b • e ∘ c) = polynomial_rings_eq_lem_4420 c ∧
    mvpoly_poly_eq_lem_4 ℂ (Set.range (Sum.elim (a • e ∘ x) (b • e ∘ c))) = mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x ∪ linear_recurrence_le_lem c) + 2 ∧ mvpoly_poly_eq_lem_4 ℂ (Set.range (a • e ∘ x)) = mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x) + 1 ∧ mvpoly_poly_eq_lem_4 ℂ (Set.range (b • e ∘ c)) = mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem c) + 1
def IsMatrixLinearExistsPred156 : Prop := IsArtinGaloisEqPred2076 fun {ι κ _ _ _ _ _} x c => ∃ g ∉ idealDef_142 x c, ∀ (k : Type) [Field k] [Algebra ℂ k] (x' : ι → k) (c' : κ → k), x' ≠ 0 → c' ≠ 0 → idealDef_142 x c ≤ idealDef_142 x' c' → g ∉ idealDef_142 x' c' →
  mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x' ∪ linear_recurrence_le_lem c') + mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem c) ≤ mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x ∪ linear_recurrence_le_lem c) + mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem c') ∧ mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x' ∪ linear_recurrence_le_lem c') + mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x) ≤ mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x ∪ linear_recurrence_le_lem c) + mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x')
def IsMatrixLinearEqPred186 : Prop := IsPolynomialRingsIffPred → IsMatrixLinearIffPred104 → IsMatrixLinearExistsPred156
def IsArtinGaloisExistsPred328 : Prop := ∀ d (C : ArtinGaloisNs2926 d) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (y : C.κ → Ω), 2 ≤ d → y ≠ 0 → C.J ≤ polyIdealPrimeDef ℂ y → C.J ≤ polynomial_rings_eq_lem_4420 y ∧
  ∀ n, (∀ (σ : Ω ≃ₐ[ℂ] Ω) a (c : Ω), σ ∘ y = c • mvpoly_poly_tot_deg_ne_zero_lem C.F a y → ∃ c' : Ω, c' ≠ 0 ∧ ⇑(σ ^ n) ∘ y = c' • mvpoly_poly_tot_deg_ne_zero_lem C.F (a * n) y) ∧ mvpoly_poly_tot_deg_ne_zero_lem C.F n y ≠ 0 ∧ C.J ≤ polyIdealPrimeDef ℂ (mvpoly_poly_tot_deg_ne_zero_lem C.F n y) ∧ WittSubspaceNs1056 (linear_recurrence_le_lem (mvpoly_poly_tot_deg_ne_zero_lem C.F n y)) (linear_recurrence_le_lem y) ∧ WittSubspaceNs1056 (linear_recurrence_le_lem y) (linear_recurrence_le_lem (mvpoly_poly_tot_deg_ne_zero_lem C.F n y)) ∧ ∀ a : Ω, mvpoly_poly_tot_deg_ne_zero_lem C.F n (a • y) = a ^ d ^ n • mvpoly_poly_tot_deg_ne_zero_lem C.F n y
def IsMatrixLinearIffPred116 : Prop := ∀ N, (∀ S : Set (Fin (N + 1) → ℂ), SchemesCurvesPointsNs S → ∀ o, (∃ y ∈ S, y o ≠ 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω),
    x o = 1 ∧ IsPolynomialRingsNeZeroPred2 x = S ∧ adjoin ℂ (Set.range x) = ⊤) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω), x ≠ 0 → SchemesCurvesPointsNs (IsPolynomialRingsNeZeroPred2 x) ∧ mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x) + 1 = dim (IsPolynomialRingsNeZeroPred2 x) ∧
  ConvexMeasureNs106 (polynomial_rings_eq_lem_4420 x) (dim (IsPolynomialRingsNeZeroPred2 x)) ∧ (∀ P, P ∈ polynomial_rings_eq_lem_4420 x ↔ ∀ y ∈ IsPolynomialRingsNeZeroPred2 x, eval y P = 0) ∧ (∀ S, SchemesCurvesPointsNs S → (∀ e (P : CoreArithmeticNs226 _), P.IsHomogeneous e → (aeval x P = 0 ↔ ∀ y ∈ S, eval y P = 0)) → IsPolynomialRingsNeZeroPred2 x = S) ∧
  (∀ d (f : PolynomialRingsNs582 ℂ N d) n, 2 ≤ d → f.matrix_linear_exists_lem_20^[n] '' IsPolynomialRingsNeZeroPred2 x = IsPolynomialRingsNeZeroPred2 (mvpoly_poly_tot_deg_ne_zero_lem f.F n x)) ∧ ∀ o, x o = 1 → IsMvpolyPolyIdealLePred6 (polyIdealPrimeDef ℂ x) = {y ∈ IsPolynomialRingsNeZeroPred2 x | y o = 1} ∧ ∀ T,
    (T ∈ gen (polyIdealPrimeDef ℂ x) → IsPolynomialRingsNeZeroPred2 x ⊆ closure (co T)) ∧ (IsMvpolyPolyEqZeroPred34 (co T) (IsPolynomialRingsNeZeroPred2 x) ↔ ∃ᶠ y in gen (polyIdealPrimeDef ℂ x), y ∈ co T)
def TensorLiouvilleNs18 : Prop := ∀ N M, (∀ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ), IsArtinGaloisNeZeroPred Z → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω),
    x ≠ 0 ∧ c ≠ 0 ∧ MatrixLinearNs380 x c = Z) ∧ ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] (x : Fin (N + 1) → Ω) (c : Fin (M + 1) → Ω), x ≠ 0 → c ≠ 0 → IsArtinGaloisNeZeroPred (MatrixLinearNs380 x c) ∧
  mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem x ∪ linear_recurrence_le_lem c) + 2 = dim (MatrixLinearNs380 x c) ∧ ConvexMeasureNs106 (idealDef_142 x c) (dim (MatrixLinearNs380 x c)) ∧ (∀ P, P ∈ idealDef_142 x c ↔ ∀ y ∈ MatrixLinearNs380 x c, eval y P = 0) ∧ (· ∘ Sum.inl) '' MatrixLinearNs380 x c = IsPolynomialRingsNeZeroPred2 x ∧ (· ∘ Sum.inr) '' MatrixLinearNs380 x c = IsPolynomialRingsNeZeroPred2 c
end PolynomialRingsNs2250.T
