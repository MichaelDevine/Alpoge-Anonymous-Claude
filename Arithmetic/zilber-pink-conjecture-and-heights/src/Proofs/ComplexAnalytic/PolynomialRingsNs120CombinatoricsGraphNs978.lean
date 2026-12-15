import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.ArtinGalois.PureShimuraBoundsAbs436

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev CombinatoricsGraphNs978 (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def MatrixLinearNs1610 (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def ArtinGaloisNs846 (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def PolynomialRingsNs1074 {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, MatrixLinearNs466 R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure PolynomialRingsNs1454 (F : ℕ → ℕ) : Prop where
  matrixLinearDef_1292 : PolynomialRingsNs712 F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), MatrixLinearNs466 R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def CoreArithmeticNs3388 (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, PolynomialRingsNs1074 ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def CoreArithmeticNs226 (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def PolynomialRingsNs1072 (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, CoreArithmeticNs226 R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def ArtinGaloisNs144 (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, PolynomialRingsNs1072 R (MatrixLinearNs1610 ρ a) f ∧
  (∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ MatrixLinearNs1610 ρ a, φ x k = f x i
def PolynomialRingsNs50 (ρ : ℝ) (φ : V a → V r) : Prop := ArtinGaloisNs144 ζ R ρ φ ∧ ∀ x ∈ MatrixLinearNs1610 ρ a, Function.Injective (fderiv ℂ φ x)
def CoreArithmeticNs1474 (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, PolynomialRingsNs50 ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ ArtinGaloisNs846 (a i), φ i x = p
def IsDiffMatrixExistsPred6 (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, PolynomialRingsNs1074 ζ R Q →
  (∀ x ∈ MatrixLinearNs1610 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ MatrixLinearNs1610 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def convex_measure_eq_lem_120 (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def ArtinGaloisNs2186 (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, PolynomialRingsNs1454 ζ F → ContainsSpecialLinear R → P ζ R (F^[k] R)

def IsSumLtPred2 : Prop := ArtinGaloisNs2186 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (MatrixLinearNs1610 ρ a) → AnalyticOnNhd ℂ h (MatrixLinearNs1610 ρ a) → (∀ i, CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 ρ a) (g · i)) → PolynomialRingsNs1074 ζ R Q →
  (∀ x ∈ MatrixLinearNs1610 ρ a, (convex_measure_eq_lem_120 Q (g x)).eval (h x) = 0) → (∃ x ∈ MatrixLinearNs1610 ρ a, convex_measure_eq_lem_120 Q (g x) ≠ 0) → CoreArithmeticNs3388 ζ R' (MatrixLinearNs1610 ρ a) h
def IsMatrixLinearEqPred1446 : Prop := ArtinGaloisNs2186 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), ArtinGaloisNs144 ζ R ρ φ → AnalyticOnNhd ℂ φ (MatrixLinearNs1610 ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → ArtinGaloisNs144 ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), ArtinGaloisNs144 ζ R ρ' ψ → Set.MapsTo ψ (MatrixLinearNs1610 ρ' a') (MatrixLinearNs1610 ρ a) → ArtinGaloisNs144 ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), ArtinGaloisNs144 ζ R ρ φ' → ArtinGaloisNs144 ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (MatrixLinearNs1610 ρ a) →
    (∀ i, PolynomialRingsNs1074 ζ R (Q i) ∧ ∀ x ∈ MatrixLinearNs1610 ρ a, (convex_measure_eq_lem_120 (Q i) (φ x)).eval (h x i) = 0 ∧ (convex_measure_eq_lem_120 (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      ArtinGaloisNs144 ζ R' ρ h
def IsMatrixExistsPred44 : Prop := ArtinGaloisNs2186 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (MatrixLinearNs1610 1000 a) → CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) f →
  ∀ x ∈ MatrixLinearNs1610 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def IsAnalyticNormAbsExistsPred : Prop := ArtinGaloisNs2186 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (MatrixLinearNs1610 1000 a) → CoreArithmeticNs3388 ζ R (MatrixLinearNs1610 1000 a) f →
  (∀ x ∈ MatrixLinearNs1610 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ MatrixLinearNs1610 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def IsAnalyticNormLePred : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (MatrixLinearNs1610 3 a) → (∀ x ∈ MatrixLinearNs1610 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ MatrixLinearNs1610 2 a, ∀ y ∈ MatrixLinearNs1610 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def IsNormLePred34 : Prop := ArtinGaloisNs2186 1 fun ζ R R' => ∀ a ≤ R, CoreArithmeticNs1474 ζ R' (ArtinGaloisNs846 a) fun a' ψ =>
  Set.MapsTo ψ (MatrixLinearNs1610 1000 a') (MatrixLinearNs1610 (1 + 1 / R) a) ∧ ∀ x ∈ MatrixLinearNs1610 1000 a', ∀ y ∈ MatrixLinearNs1610 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def IsContNormAbsExistsPred : Prop := ArtinGaloisNs2186 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → PolynomialRingsNs50 ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ ArtinGaloisNs846 a, ∃ M ∈ 𝒜, ∃ w ∈ ArtinGaloisNs846 a, mono M w = x
def FinrankMeasurableSubmoduleStruct : Prop := ArtinGaloisNs2186 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, PolynomialRingsNs1074 ζ R Q → ∀ p p' : V r,
  (∀ P, PolynomialRingsNs1074 ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (convex_measure_eq_lem_120 Q p).degree = (convex_measure_eq_lem_120 Q p').degree ∧ (convex_measure_eq_lem_120 Q p).roots.toFinset.card = (convex_measure_eq_lem_120 Q p').roots.toFinset.card
def IsPolySeparableInjExistsPred : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (MatrixLinearNs1610 (ρ ^ d.factorial) a)) →
  (∀ x ∈ MatrixLinearNs1610 (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (MatrixLinearNs1610 ρ a) ∧
    ∀ w ∈ MatrixLinearNs1610 ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def MvpolyPolyIdealStruct148 : Prop := ArtinGaloisNs2186 60 fun ζ R R' => ∀ a k (r : V a → V k), ArtinGaloisNs144 ζ R 1000 r → (∀ x ∈ MatrixLinearNs1610 1000 a, Function.Injective (r x)) →
  CoreArithmeticNs1474 ζ R' {p : V (a + 1) | Fin.tail p ∈ ArtinGaloisNs846 a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ MatrixLinearNs1610 1000 a', Fin.tail (ψ w) ∈ MatrixLinearNs1610 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def IsArtinGaloisEqPred1606 : Prop := ∀ s (ζ : V s) F R R₁ r, PolynomialRingsNs1454 ζ F → ContainsSpecialLinear R → r ≤ R → F^[5] R ≤ R₁ →
  CoreArithmeticNs1474 ζ R₁ (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ (F^[5] R)) → CoreArithmeticNs1474 ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (IsDiffMatrixExistsPred6 ζ R)
def IsComplexAnalyticLePred6 : Prop := ∀ s (ζ : V s) F R r, PolynomialRingsNs1454 ζ F → ContainsSpecialLinear R → r ≤ R → CoreArithmeticNs1474 ζ (F^[115 * r] R) (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ R)
def IsComplexAnalyticExistsPred18 : Prop := ∀ s (ζ : V s), ∃ F, PolynomialRingsNs1454 ζ F
def IsComplexAnalyticLePred : Prop := ∀ s (ζ : V s) R, ContainsSpecialLinear R → s ≤ R → (∀ i, PolynomialRingsNs410 R (ζ i)) → PolynomialRingsNs1454 ζ fun t => A 10 (t + R)

def IsPolynomialRingsExistsPred124 (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def MatrixLinearNs2108 (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def complexAnalyticDef_42 {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def sumPolyDef (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def IsMatrixLinearNeZeroPred4 : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, sumPolyDef (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖sumPolyDef (n * (K + 2) + 1) p g z‖ ≤ absDef_436 3 (n + K + 9) * B ∧
      ‖deriv (sumPolyDef (n * (K + 2) + 1) p g) z‖ ≤ absDef_436 3 (n + K + 9) * B * Real.exp (-π * z.im)
def CoreArithmeticNs1770 : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (IsPolynomialRingsExistsPred124 (3 / 4) a) →
  (∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ IsPolynomialRingsExistsPred124 (1 / 2) a, ‖f z - eval (complexAnalyticDef_42 z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev matrixDef_346 (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure TensorLiouvilleNs16 (R : ℕ) {a n q : ℕ} (G : V a → matrixDef_346 n q) (G' : V a → matrixDef_346 q n) (T : Fin a → CombinatoricsGraphNs978 n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  matrix_linear_eq_lem_6810 : ∀ i k, AnalyticOnNhd ℂ (G · i k) (IsPolynomialRingsExistsPred124 (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (IsPolynomialRingsExistsPred124 (3 / 4) a)
  threeSiteGhzOrWittVar : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  convex_measure_exists_lem_240 : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  matrixLinearDef_1292 : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def WittSubspaceNs1120 (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → matrixDef_346 n q) : Prop := ∀ j, ∃ Ω : V a → CombinatoricsGraphNs978 q,
  (∀ i k, CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : matrixDef_346 n q) i k
def MvpolyPolyTotDegStruct32 : Prop := ∀ R a n q m (f : V a → V m) (G : V a → matrixDef_346 n q) G' T, ContainsSpecialLinear R → TensorLiouvilleNs16 R G G' T → PolynomialRingsNs1072 R (IsPolynomialRingsExistsPred124 (3 / 4) a) f → WittSubspaceNs1120 R f G →
  (∀ j, CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) f (· j) ∧ CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) f (complexAnalyticDef_42 · j) ∧ CoreArithmeticNs226 R (IsPolynomialRingsExistsPred124 (3 / 4) a) f fun z => (complexAnalyticDef_42 z j)⁻¹) →
  ∃ B : V a → matrixDef_346 q n, (∀ i k, CoreArithmeticNs226 (A 1 R) (IsPolynomialRingsExistsPred124 (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ MatrixLinearNs2108 a, ∀ i k, ‖(G z * B z - 1 : CombinatoricsGraphNs978 n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : CombinatoricsGraphNs978 n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end PureShimuraBounds.PolynomialRingsNs120
