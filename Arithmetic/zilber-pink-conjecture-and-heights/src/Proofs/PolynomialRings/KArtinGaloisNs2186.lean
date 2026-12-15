import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open MvPolynomial Matrix Filter

def ArtinGaloisNs2186 (K : Type) [Field K] (P : ∀ (α β : Type) [MatrixLinearNs44 K α] [MatrixLinearNs44 K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (R : ℕ), ContainsSpecialLinear R → diff_deriv_eq_lem K α ≤ R → diff_deriv_eq_lem K β ≤ R → P α β R

def IsNormAbsNeZeroPred : Prop := ∀ R (z : ℂ), PolynomialRingsNs410 R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ PolynomialRingsNs410 R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, PolynomialRingsNs410 R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def IsPolynomialRingsEqPred330 : Prop := (ArtinGaloisNs2186 ℂ fun α β _ _ R => ∀ (a : α) (b : β), IsArtinGaloisEqPred1018 ℂ R a → ArtinGaloisNs2632 ℂ R a b → IsArtinGaloisEqPred1018 ℂ (A 1 R) b) ∧
  (ArtinGaloisNs2186 ℝ fun α β _ _ R => ∀ (a : α) (b : β), IsArtinGaloisEqPred1018 ℝ R a → ArtinGaloisNs2632 ℝ R a b → IsArtinGaloisEqPred1018 ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), ContainsSpecialLinear R → (PolynomialRingsNs410 R z → IsArtinGaloisEqPred1018 ℝ (A 1 R) z) ∧ (IsArtinGaloisEqPred1018 ℝ R z → PolynomialRingsNs410 (A 1 R) z)
def IsPolyDiscrFinrankExistsPred2 : Prop := ∀ R (S : Set ℂ), ContainsSpecialLinear R → (∀ z ∈ S, PolynomialRingsNs410 R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, PolynomialRingsNs410 (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, PolynomialRingsNs410 (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def FinrankCardStruct : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, ContainsSpecialLinear R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → CoreArithmeticNs1650 k η x → ArtinGaloisNs2632 ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    CoreArithmeticNs1650 k' (A 1 R * (η + 1)) z
def CardStruct10 : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), ContainsSpecialLinear R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, IsArtinGaloisEqPred1018 ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def MatrixLinearNs502 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) : Prop := ArtinGaloisNs2186 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def IsPolynomialRingsEqPred1502 : Prop := MatrixLinearNs502 artinGaloisDef_1422
def IsPolynomialRingsEqPred648 : Prop := MatrixLinearNs502 IsArtinGaloisLePred46
def IsPolynomialRingsEqPred970 : Prop := MatrixLinearNs502 IsMvpolyPolyValNePred
def IsMvpolyPolyDerivIffPred2 (K : Type) [Field K] : Prop := ArtinGaloisNs2186 K fun α β _ _ R => MatrixLinearNs2040 K R (id : α → α) ∧ MatrixLinearNs2040 K R (Prod.fst : α × β → α) ∧
  MatrixLinearNs2040 K R (Prod.snd : α × β → β) ∧ (∀ b : β, IsArtinGaloisEqPred1018 K R b → MatrixLinearNs2040 K R fun _ : α => b) ∧
  (∀ (γ : Type) [MatrixLinearNs44 K γ] (f : α → β) (g : β → γ), MatrixLinearNs2040 K R f → MatrixLinearNs2040 K R g → MatrixLinearNs2040 K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, MatrixLinearNs2040 K R (f i)) →
    MatrixLinearNs2040 K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ MatrixLinearNs2040 K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : CoreArithmeticNs1748 K) (f : α → β) S, MatrixLinearNs2040 K R f → IsArtinGaloisEqPred256 T R S → IsArtinGaloisEqPred256 T (A 1 R) fun w a => S w (f a)
def CoreArithmeticNs2176 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), ContainsSpecialLinear R → Fintype.card σ ≤ R → IsArtinGaloisEqPred1512 R S →
  MatrixLinearNs1698 (A 1 R) S ∧ (IsArtinGaloisEqPred1122 (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, PolynomialRingsNs410 R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def IsNcardAbsExistsPred22 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) : Prop := ArtinGaloisNs2186 K fun α β _ _ R => ∀ S : T.W → α × β → Prop, IsArtinGaloisEqPred256 T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ ArtinGaloisNs2632 K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → ArtinGaloisNs2632 K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def IsPolynomialRingsEqPred660 : Prop := IsNcardAbsExistsPred22 artinGaloisDef_1422
def IsPolynomialRingsEqPred908 : Prop := IsNcardAbsExistsPred22 IsArtinGaloisLePred46
def IsPolynomialRingsFrequentlyPred : Prop := ∀ R, ContainsSpecialLinear R → (∀ S : ℝ → Prop, MatrixLinearNs1698 R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, MatrixLinearNs1698 R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def PolynomialRingsStruct452 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), ContainsSpecialLinear R → Fintype.card σ ≤ R → MatrixLinearNs1698 R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, PolynomialRingsNs410 (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def PolynomialRingsNs1990 : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), ContainsSpecialLinear R → IsArtinGaloisEqPred1122 R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def MatrixLinearNs1474 : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), ContainsSpecialLinear R → IsArtinGaloisEqPred1122 R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def SubmoduleCardAbsStruct6 : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), ContainsSpecialLinear R → Fintype.card σ ≤ R → IsArtinGaloisEqPred1512 R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | IsArtinGaloisEqPred1018 ℂ (A 5 R) x}

def IsMvpolyPolySubmoduleExistsPred20 : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), ContainsSpecialLinear R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def MvpolyPolyMatrixStruct24 : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), ContainsSpecialLinear R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, PolynomialRingsNs8 R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def CardStruct106 : Prop := ∀ (α σ : Type) [MatrixLinearNs44 ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, ContainsSpecialLinear R → diff_deriv_eq_lem ℂ α ≤ R → Fintype.card σ ≤ R →
  IsArtinGaloisEqPred1512 R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (IsArtinGaloisEqPred1018 ℂ R a → q = Ideal.span {f ∈ q | PolynomialRingsNs8 (A 9 R) f})
def IsMatrixLinearIffPred134 : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), ContainsSpecialLinear R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end PureShimuraBounds.K
