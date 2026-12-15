import Proofs.PolynomialRings.ArtinGaloisNs880LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure ConvexMeasureNs860 where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [matrix_linear_le_lem_562 : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [matrixLinearDef_1292 : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] ConvexMeasureNs860.r ConvexMeasureNs860.al ConvexMeasureNs860.matrix_linear_le_lem_562 ConvexMeasureNs860.on ConvexMeasureNs860.matrixLinearDef_1292
variable {p} (S : ConvexMeasureNs860 p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def MatrixLinearNs1586 {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace ConvexMeasureNs860
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def SchemesCurvesNs450 (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def CoreArithmeticNs3552 (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, MatrixLinearNs1586 ε (ρ g - 1)
def PolynomialRingsNs654 (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def MatrixLinearNs1454 (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.SchemesCurvesNs450 N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    MatrixLinearNs1586 (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure IsMatrixLinearEqPred1230 (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  matrix_linear_prop_lem_2132 : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  polynomial_rings_prop_of_mvpoly_poly_lem_412 : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  matrix_linear_le_lem_2338 : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.SchemesCurvesNs450 N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.SchemesCurvesNs450 (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  IsMvpolyPolyCoeffNeZeroPred : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.SchemesCurvesNs450 S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.SchemesCurvesNs450 ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end ConvexMeasureNs860
def IsMatrixLinearPropPred20 (Q : ∀ {p : ℕ} [Fact p.Prime], ConvexMeasureNs860 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : ConvexMeasureNs860 p) ζ A,
  CompleteSpace S.Λ → S.IsMatrixLinearEqPred1230 ζ A → Q S
def IsMatrixPrimePropPred2 (Q : ∀ {p : ℕ} [Fact p.Prime] (S : ConvexMeasureNs860 p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := IsMatrixLinearPropPred20 fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def IsNormExistsPred28 : Prop := IsMatrixLinearPropPred20 fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.SchemesCurvesNs450 (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.SchemesCurvesNs450 (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def IsPolynomialRingsEqPred990 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : ConvexMeasureNs860 p) ζ A, S.IsMatrixLinearEqPred1230 ζ A → ∀ x, S.SchemesCurvesNs450 ⊤ x → x ∈ closure {y | y ∈ A ∧ S.SchemesCurvesNs450 ⊤ y}
def AbelianHeightsNs24 : Prop := IsMatrixPrimePropPred2 fun {p _} S κ _ _ ρ => S.CoreArithmeticNs3552 ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.PolynomialRingsNs654 N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, MatrixLinearNs1586 r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, MatrixLinearNs1586 (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def IsMatrixExistsPred16 : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), MatrixLinearNs1586 r (U - 1) → ∃ B U' : Matrix κ κ A, MatrixLinearNs1586 (r * c) (B - 1) ∧ MatrixLinearNs1586 (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def IsMatrixPrimeNormExistsPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : ConvexMeasureNs860 p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → MatrixLinearNs1586 (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, MatrixLinearNs1586 ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    MatrixLinearNs1586 (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def IsMatrixExistsPred212 : Prop := IsMatrixLinearPropPred20 fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.CoreArithmeticNs3552 ρ → S.PolynomialRingsNs654 N ρ → (∀ g ∈ N, MatrixLinearNs1586 ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.MatrixLinearNs1454 ρ Θ ∧ MatrixLinearNs1586 C Θ
def IsMatrixExistsPred180 : Prop := IsMatrixPrimePropPred2 fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ witt_fld,
  S.MatrixLinearNs1454 ρ Θ → S.MatrixLinearNs1454 ρ' witt_fld → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = witt_fld * S.up T
def IsMatrixLinearEqPred1784 : Prop := IsMatrixPrimePropPred2 fun S _ _ _ ρ => ∀ Θ g, S.PolynomialRingsNs654 ⊤ ρ → S.MatrixLinearNs1454 ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def IsNcardExistsPred28 : Prop := IsMatrixPrimePropPred2 fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.CoreArithmeticNs3552 ρ → S.PolynomialRingsNs654 N ρ → S.MatrixLinearNs1454 ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' witt_fld, S.CoreArithmeticNs3552 ρ' → S.PolynomialRingsNs654 N ρ' → S.MatrixLinearNs1454 ρ' witt_fld → (∀ g ∈ N, MatrixLinearNs1586 δ (ρ' g - ρ g)) → MatrixLinearNs1586 ε (witt_fld - Θ)
def IsMatrixPrimeNormExistsPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : ConvexMeasureNs860 p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.MatrixLinearNs1454 ρ Θ → S'.MatrixLinearNs1454 ρ' (Θ.map f)
def IsMatrixLinearExistsPred184 : Prop := IsMatrixPrimePropPred2 fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.MatrixLinearNs1454 ρ (diagonal fun i => (w i : S.Λ))
def IsCompactNormExistsPred : Prop := IsMatrixPrimePropPred2 fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.CoreArithmeticNs3552 ρ → S.PolynomialRingsNs654 N ρ → S.MatrixLinearNs1454 ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def IsMatrixLinearEqPred1916 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : ConvexMeasureNs860 p) ζ, S.IsMatrixLinearEqPred1230 ζ ⊤ → ∃ (S' : ConvexMeasureNs860 p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.IsMatrixLinearEqPred1230 (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : ConvexMeasureNs860 p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open ArtinGaloisNs880 (LinearRecurrenceNs94 CoreArithmeticNs3786 IsPolynomialRingsEqPred1472 IsIdealPrimeValExistsPred2 matrix_linear_eq_of_sum_lem_48 PolynomialRingsNs234 CoreArithmeticNs3162 matrix_linear_prop_lem_28)
def IsFinrankLePred58 : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : LinearRecurrenceNs94, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : LinearRecurrenceNs94, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure MatrixLinearNs1644 (u : CoreArithmeticNs3786 p) (S : ConvexMeasureNs860 p) (ι : ℂ ≃+* S.Λ) (k : S.G →* LinearRecurrenceNs94) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  galois_mem_lem_4 : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, IsPolynomialRingsEqPred1472 (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  val_lt_lem_294 : (∀ N ∈ S.𝒪, ∃ b, u.PolynomialRingsNs410 b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.PolynomialRingsNs410 b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def CoreArithmeticNs4000 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p), (∀ σ : LinearRecurrenceNs94, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, IsPolynomialRingsEqPred1472 σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def IsPolyDiscrFinrankExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p), 2 < p → ∃ S ι k ζ A, MatrixLinearNs1644 u S ι k ∧ S.IsMatrixLinearEqPred1230 ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def ConvexMeasureStruct12 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : CoreArithmeticNs3786 p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def ArtinGaloisNs2632 : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def IsPrimeAbsMemPred : Set LinearRecurrenceNs94 := {σ | σ ∈ matrix_linear_eq_of_sum_lem_48 e ∧ ∀ j, σ (t j) = t j}
def IsPrimePrimeLtPred (Q : ∀ {p : ℕ} [Fact p.Prime] (u : CoreArithmeticNs3786 p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p) e t O, 2 < p → ArtinGaloisNs880.ArtinGaloisNs2220 u e O → ArtinGaloisNs2632 u e t → Q u e t O
def MvpolyPolyStruct196 : Prop := IsPrimePrimeLtPred fun u e t _ => ∃ u' s, PolynomialRingsNs234 u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def IsInjExistsPred16 : Prop := IsPrimePrimeLtPred fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def MatrixLinearNs2598 : Prop := IsPrimePrimeLtPred fun {p _} u e t O => ∀ u' s x (m : ℕ), PolynomialRingsNs234 u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ IsPrimeAbsMemPred u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def CoreArithmeticNs2176 : Prop := IsPrimePrimeLtPred fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ IsPrimeAbsMemPred u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ IsPrimeAbsMemPred u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def IsPolyCoeffNatDegNeZeroPred8 : Prop := IsPrimePrimeLtPred fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), PolynomialRingsNs234 u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ IsPrimeAbsMemPred u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ IsPrimeAbsMemPred u e t, IsPolynomialRingsEqPred1472 (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ IsPrimeAbsMemPred u e t, IsPolynomialRingsEqPred1472 (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def ArtinGaloisNs1938 {n : ℕ} (ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) : Prop := CoreArithmeticNs3162 (matrix_linear_eq_of_sum_lem_48 e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ matrix_linear_eq_of_sum_lem_48 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def IsArtinGaloisEqPred2012 : Prop := IsPrimePrimeLtPred fun {p _} u e _ O => ∀ n (ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) (ε : ℝ), ArtinGaloisNs1938 u e ρ → 0 < ε → ∀ h ∈ matrix_linear_eq_of_sum_lem_48 e, ¬ MatrixLinearNs1586 ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ matrix_linear_eq_of_sum_lem_48 e, MatrixLinearNs1586 ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def IsNormExistsPred12 : Prop := IsPrimePrimeLtPred fun {p _} u e t O => ∀ n (ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) u' s, ArtinGaloisNs1938 u e ρ → PolynomialRingsNs234 u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : ConvexMeasureNs860 p) (k : S.G →* LinearRecurrenceNs94), (∃ ζ A, S.IsMatrixLinearEqPred1230 ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = IsPrimeAbsMemPred u e t ∧ (S.CoreArithmeticNs3552 fun g => matrix_linear_prop_lem_28 (ρ (k g))) ∧
    ∀ (u₀ : CoreArithmeticNs3786 p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), MatrixLinearNs1644 u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def IsMatrixLinearEqPred598 : Prop := IsMatrixPrimeNormExistsPred → IsNormExistsPred28
def IsMatrixLinearEqPred1476 : Prop := IsNormExistsPred28 → AbelianHeightsNs24 → IsMatrixExistsPred16 → IsMatrixPrimeNormExistsPred → IsMatrixExistsPred212
def IsMatrixLinearEqPred204 : Prop := IsNormExistsPred28 → IsMatrixExistsPred180
def IsMatrixLinearEqPred86 : Prop := IsMatrixExistsPred180 → IsMatrixLinearEqPred1784
def IsComplexAnalyticEqPred76 : Prop := IsMatrixExistsPred212 → IsMatrixExistsPred180 → IsNcardExistsPred28
def IsConvexMeasureEqPred40 : Prop := IsMatrixExistsPred212 → IsMatrixExistsPred180 → IsCompactNormExistsPred
def IsMatrixLinearEqPred438 : Prop := IsFinrankLePred58 → CoreArithmeticNs4000 → IsPolyDiscrFinrankExistsPred2
def IsMatrixLinearEqPred662 : Prop := CoreArithmeticNs4000 → IsInjExistsPred16
def IsMatrixLinearEqPred548 : Prop := IsInjExistsPred16 → ConvexMeasureStruct12 → MatrixLinearNs2598
def IsMatrixLinearEqPred512 : Prop := IsFinrankLePred58 → CoreArithmeticNs4000 → IsInjExistsPred16 → IsPolyCoeffNatDegNeZeroPred8
def IsMatrixLinearEqPred1524 : Prop := IsMatrixLinearEqPred1916 → CoreArithmeticNs4000 → ConvexMeasureStruct12 → IsInjExistsPred16 → MatrixLinearNs2598 → CoreArithmeticNs2176 → IsPolyCoeffNatDegNeZeroPred8 → IsArtinGaloisEqPred2012 → IsNormExistsPred12
def IsMatrixLinearEqPred1874 : Prop := IsMatrixExistsPred212 → IsMatrixExistsPred180 → IsMatrixLinearEqPred1784 → IsNcardExistsPred28 → IsMatrixPrimeNormExistsPred4 → IsMatrixLinearExistsPred184 → IsCompactNormExistsPred → CoreArithmeticNs4000 → IsPolyDiscrFinrankExistsPred2 → MvpolyPolyStruct196 → IsNormExistsPred12 → ArtinGaloisNs880.IsPrimeExistsPred76
def IsMatrixLinearEqPred738 : Prop := IsPolynomialRingsEqPred990 → CoreArithmeticNs4000 → IsPolyDiscrFinrankExistsPred2 → ArtinGaloisNs880.IsMvpolyPolyPrimeLtPred2
end PureShimura.MatrixLinearNs1454
