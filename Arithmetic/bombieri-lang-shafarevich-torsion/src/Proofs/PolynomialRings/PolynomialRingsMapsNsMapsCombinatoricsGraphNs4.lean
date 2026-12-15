import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsMapsNs
open MvPolynomial DynamicalSetting Filter Topology

section maps
variable {k : Type} [Field k] {N d : ℕ}

abbrev CombinatoricsGraphNs4 (N d : ℕ) : Type := Finset.finsuppAntidiag (Finset.univ : Finset (Fin (N + 1))) d
abbrev MatrixLinearNs44 (N d : ℕ) : Type := Fin (N + 1) × CombinatoricsGraphNs4 N d
def forms (f : MatrixLinearNs44 N d → k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k := ∑ α : CombinatoricsGraphNs4 N d, monomial α.1 (f (i, α))
def matrix_linear_exists_lem_20 (f : MatrixLinearNs44 N d → k) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (forms f i)
def TensorLiouvilleTellNs (N d : ℕ) (k : Type) [Field k] : Set (MatrixLinearNs44 N d → k) := {f | ∀ x, matrix_linear_exists_lem_20 f x = 0 → x = 0}
def ArtinGaloisNs4 (f g : MatrixLinearNs44 N d → k) : Prop :=
  ∃ γ : (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k), ∀ x, matrix_linear_exists_lem_20 g (γ x) = γ (matrix_linear_exists_lem_20 f x)
def matrix_linear_eq_lem_128 (f : MatrixLinearNs44 N d → k) : MvPolynomial (Fin (N + 1)) k := (Matrix.of fun i j => pderiv j (forms f i)).det
def IsMvpolyPolyExistsPred44 (f : MatrixLinearNs44 N d → k) : Prop :=
  ∃ P : MvPolynomial (Fin (N + 1)) k, P ≠ 0 ∧ ∀ x, eval x (matrix_linear_eq_lem_128 f) = 0 → ∀ n, eval ((matrix_linear_exists_lem_20 f)^[n] x) P = 0
def IsMvpolyPolyAbsNeZeroPred8 (f : MatrixLinearNs44 N d → k) (P Q : MvPolynomial (Fin (N + 1)) k) : Prop :=
  ∀ x, (∀ y, matrix_linear_exists_lem_20 f y = x → eval y (matrix_linear_eq_lem_128 f) ≠ 0) → eval x Q = ∏ᶠ y ∈ {y | matrix_linear_exists_lem_20 f y = x}, eval y P
def push (f : MatrixLinearNs44 N d → k) (P : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin (N + 1)) k :=
  Classical.epsilon (IsMvpolyPolyAbsNeZeroPred8 f P)
def spec (f : MatrixLinearNs44 N d → k) (n : ℕ) : Set k :=
  {J | ∃ x, x ≠ 0 ∧ (matrix_linear_exists_lem_20 f)^[n] x = x ∧ J = ∏ i ∈ Finset.range n, eval ((matrix_linear_exists_lem_20 f)^[i] x) (matrix_linear_eq_lem_128 f)}
def IsPolynomialRingsExistsPred218 (Y : Set (MatrixLinearNs44 N d → k)) : Prop :=
  Irred (TensorLiouvilleTellNs N d k) Y ∧ dim Y = 1 ∧ (∀ f ∈ Y, ∀ g ∈ Y, spec f = spec g) ∧ ∃ f ∈ Y, ∃ g ∈ Y, ¬ ArtinGaloisNs4 f g
def absDef_208 (N d : ℕ) (k : Type) [Field k] : Set (MatrixLinearNs44 N d → k) := ⋃₀ {Y | IsPolynomialRingsExistsPred218 Y}
def power_2 (N d : ℕ) (k : Type) [Field k] : MatrixLinearNs44 N d → k := fun p => if p.2.1 = Finsupp.single p.1 d then 1 else 0
def IsMvpolyPolyExistsPred4 (f : MatrixLinearNs44 1 d → k) : Prop := ∃ q : MvPolynomial (Fin 2) k,
  q.IsHomogeneous 4 ∧ Squarefree q ∧ matrix_linear_eq_lem_128 f ^ 2 * q = C ((d : k) ^ 3) * bind₁ (forms f) q
end maps

section matrixDef_584
variable {N d : ℕ}
def suppCoeffDef_2 (f : MatrixLinearNs44 N d → ArtinGaloisStruct462) (n : ℕ) : ℝ :=
  height_2 (fun α : ((push f)^[n] (matrix_linear_eq_lem_128 f)).support => ((push f)^[n] (matrix_linear_eq_lem_128 f)).coeff α) / (d : ℝ) ^ ((N + 1) * n)
def polynomialRingsDef_1086 (f : MatrixLinearNs44 N d → ArtinGaloisStruct462) : ℝ := limUnder atTop (suppCoeffDef_2 f)
def absDef_164 (f : MatrixLinearNs44 N d → ArtinGaloisStruct462) : ℝ := sInf (height_2 '' {g | ArtinGaloisNs4 f g})
def PolynomialRingsDegreesNs (f : MatrixLinearNs44 N d → ArtinGaloisStruct462) (D : ℕ) : Prop := ∃ T : Fin D → MatrixLinearNs44 N d → ArtinGaloisStruct462, ∀ σ : ArtinGaloisStruct462 ≃+* ArtinGaloisStruct462, ∃ j, ArtinGaloisNs4 (σ ∘ f) (T j)
end matrixDef_584

def IsTendstoExistsPred6 : Prop := ∀ N d, 2 ≤ d → ∀ f ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462, (∀ P, ∃! Q, IsMvpolyPolyAbsNeZeroPred8 f P Q) ∧
  Tendsto (suppCoeffDef_2 f) atTop (𝓝 (polynomialRingsDef_1086 f)) ∧ (∀ g, ArtinGaloisNs4 f g → polynomialRingsDef_1086 g = polynomialRingsDef_1086 f) ∧ (IsMvpolyPolyExistsPred44 f → polynomialRingsDef_1086 f = 0)
def IsMvpolyPolyExistsPred170 : Prop := ∀ N d, 2 ≤ d → ∀ (m : ℕ) (P : Fin (m + 1) → MvPolynomial (MatrixLinearNs44 N d) ArtinGaloisStruct462),
  (∀ f ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462, eval f (P 0) ≠ 0 ∧ (∀ g, ArtinGaloisNs4 f g → ∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) ∧
    ∃ T : Finset (MatrixLinearNs44 N d → ArtinGaloisStruct462), ∀ g ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462,
      (∀ j, eval g (P j) / eval g (P 0) = eval f (P j) / eval f (P 0)) → ∃ t ∈ T, ArtinGaloisNs4 g t) →
  ∃ C : ℝ, ∀ f ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462,
    absDef_164 f ≤ C * height_2 (fun j => eval f (P j)) + C ∧ height_2 (fun j => eval f (P j)) ≤ C * absDef_164 f + C
def PolynomialRingsNs116 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ), 2 ≤ d →
  Closed2 (TensorLiouvilleTellNs N d k) (absDef_208 N d k) ∧ power_2 N d k ∈ TensorLiouvilleTellNs N d k \ absDef_208 N d k
def IsPolynomialRingsExistsPred200 : Prop := ∀ N d, 2 ≤ d → ∃ C : ℝ, ∀ f ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462,
  polynomialRingsDef_1086 f ≤ C * absDef_164 f + C ∧ (f ∉ absDef_208 N d ArtinGaloisStruct462 → absDef_164 f ≤ C * polynomialRingsDef_1086 f + C)
def MatrixLinearNs1664 : Prop := ∀ N d, 2 ≤ d → ∀ Y : Set (MatrixLinearNs44 N d → ArtinGaloisStruct462), IsPolynomialRingsExistsPred218 Y → ∀ C : ℝ, {f ∈ Y | C * polynomialRingsDef_1086 f + C < absDef_164 f}.Infinite
def IsPolynomialRingsExistsPred12 : Prop := ∀ N d, 2 ≤ d → ∀ (D : ℕ) (b : ℝ), ∃ T : Finset (MatrixLinearNs44 N d → ArtinGaloisStruct462),
  ∀ f ∈ TensorLiouvilleTellNs N d ArtinGaloisStruct462 \ absDef_208 N d ArtinGaloisStruct462, PolynomialRingsDegreesNs f D → (polynomialRingsDef_1086 f ≤ b ∨ IsMvpolyPolyExistsPred44 f) → ∃ t ∈ T, ArtinGaloisNs4 f t

def Quantitative : Prop := IsTendstoExistsPred6 ∧ IsMvpolyPolyExistsPred170 ∧ PolynomialRingsNs116 ∧ IsPolynomialRingsExistsPred200 ∧ MatrixLinearNs1664 ∧ IsPolynomialRingsExistsPred12

def IsTendstoSumProdLePred : Prop := ∀ d, 2 ≤ d → ∀ f ∈ TensorLiouvilleTellNs 1 d ArtinGaloisStruct462, ∀ (c : Fin (2 * d - 2) → Fin 2 → ArtinGaloisStruct462),
  matrix_linear_eq_lem_128 f = ∏ j, (C (c j 1) * X 0 - C (c j 0) * X 1) →
  Tendsto (fun n : ℕ => ∑ j, height_2 ((matrix_linear_exists_lem_20 f)^[n] (c j)) / (d : ℝ) ^ n) atTop (𝓝 (polynomialRingsDef_1086 f))
def CoreArithmeticNs12 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ), 2 ≤ d → ∀ f ∈ absDef_208 1 d k, IsMvpolyPolyExistsPred4 f

end PolynomialRingsMapsNs
