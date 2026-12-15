import Proofs.CoreArithmetic.MatrixLinearNs1842CombinatoricsGraphNs978
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure ArtinGaloisNs1188 where
  𝒰 : Ultrafilter ℕ
  k : ℕ → AlgClosureLoc10
  sum_exists_of_lin_indep_lem : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto (fun m => (@discrFinrankLogDef_6 (k m) (sum_exists_of_lin_indep_lem m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev ArtinGaloisNs1188.G (S : ArtinGaloisNs1188) := Germ (S.𝒰 : Filter ℕ) ℂ
def ArtinGaloisNs1188.ht (S : ArtinGaloisNs1188) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.sum_exists_of_lin_indep_lem m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def ArtinGaloisNs1188.artinGaloisDef_1108 (S : ArtinGaloisNs1188) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def ArtinGaloisNs1188.o (S : ArtinGaloisNs1188) : Set S.G := {a | ∃ x, a = S.artinGaloisDef_1108 x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def ArtinGaloisNs1188.CoreArithmeticNs16 (S : ArtinGaloisNs1188) : Set S.G := {a | ∃ x C, a = S.artinGaloisDef_1108 x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def PolynomialRingsNs994 : Prop := ∀ S : ArtinGaloisNs1188, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.CoreArithmeticNs16 ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.artinGaloisDef_1108 x) → S.artinGaloisDef_1108 x ∈ k₀
def IsArtinGaloisMemPred42 : Prop := ∀ (S : ArtinGaloisNs1188) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (h_step_hyp_11046 : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (schemes_curves_prop_lem_1272 : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.artinGaloisDef_1108 (ξ j) ∈ S.CoreArithmeticNs16) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.artinGaloisDef_1108 (ξ j))) = ρ →
  (∀ i j, δ i (S.artinGaloisDef_1108 (ξ j)) = S.artinGaloisDef_1108 (h_step_hyp_11046 i j)) → (∀ m, @ConvexMeasureNs1494 (S.k m) (S.sum_exists_of_lin_indep_lem m) (schemes_curves_prop_lem_1272 m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (matrixLinearDef_900 : Fin ρ → Bool),
      (Matrix.of fun i j => h_step_hyp_11046 i (I j) m).det ≠ 0 ∧ (∀ j, matrixLinearDef_900 j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ schemes_curves_prop_lem_1272 m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => h_step_hyp_11046 i (I j) m).det) -
        ∑ j, if matrixLinearDef_900 j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * absDef_560 (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def IsMvpolyPolyHasDerivEventuallyPred2 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ h_step_hyp_11046 : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => h_step_hyp_11046 m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, h_step_hyp_11046 m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (h_step_hyp_11046 m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def IsMvpolyPolyHasDerivEventuallyPred : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def MatrixLinearSizeNs (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (z : Fin g → ℂ) : ℂ := sumDef_130 τ (fun i => ((c i : ℕ) : ℚ) / M) z
def derivDef_10 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c₁ : MatrixLinearNs1568 g M) (z v : Fin g → ℂ) (c : MatrixLinearNs1568 g M) : ℂ :=
  deriv (fun s : ℂ => MatrixLinearSizeNs M τ c (z + s • v) / MatrixLinearSizeNs M τ c₁ (z + s • v)) 0
def deriv_eq_lem_18 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => MatrixLinearSizeNs M τ c (z + s • v)) 0
def artinGaloisDef_1574 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c₀ : MatrixLinearNs1568 g M) (p q : MatrixLinearNs1568 g M → ℂ) : Option (Fin 4 × MatrixLinearNs1568 g M) → ℂ :=
  fun o => o.elim (hasDerivDef_8 M) fun i => ![artin_galois_eq_lem_56 M c₀ τ, fun c => (artin_galois_eq_lem_56 M c₀ τ c)⁻¹, p, q] i.1 i.2
def IsSumExistsPred106 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : MatrixLinearNs1568 g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (artinGaloisDef_1040 g → Fin 2) → ℕ) (p : (artinGaloisDef_1040 g → Fin 2) → Fin 4 → MatrixLinearNs1568 g M), ∀ τ ∈ absDef_314 g, ∀ z w,
    2 ^ g * (MatrixLinearSizeNs M τ a (z + w) * MatrixLinearSizeNs M τ b (z - w) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c') = ∑ η, hasDerivDef_8 M ^ n η *
      (MatrixLinearSizeNs M τ (p η 0) z * MatrixLinearSizeNs M τ (p η 1) z * MatrixLinearSizeNs M τ (p η 2) w * MatrixLinearSizeNs M τ (p η 3) w)
def IsMvpolyPolyAbsExistsPred4 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (MatrixLinearNs1568 g M)) (c₀ c₁ : MatrixLinearNs1568 g M),
  ∃ (𝒟 : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × MatrixLinearNs1568 g M)) ℚ),
    ∀ τ ∈ absDef_314 g, {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, MatrixLinearSizeNs M τ c₁ z ≠ 0 →
      (∀ c, derivDef_10 M τ c₁ z v c = ∑ b, MvPolynomial.aeval (artinGaloisDef_1574 M τ c₀ 0 fun e => MatrixLinearSizeNs M τ e z / MatrixLinearSizeNs M τ c₁ z) (𝒟 c b) *
        derivDef_10 M τ c₀ 0 v b) ∧ deriv_eq_lem_18 M τ c₁ z v - deriv_eq_lem_18 M τ c₀ 0 v =
        MvPolynomial.aeval (artinGaloisDef_1574 M τ c₀ (derivDef_10 M τ c₀ 0 v) fun e => MatrixLinearSizeNs M τ e z / MatrixLinearSizeNs M τ c₁ z) W
def IsMatrixExpSumExistsPred : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) (c₀ c₁ : MatrixLinearNs1568 g M) (z : Fin g → ℂ)
  (u x : MatrixLinearNs1568 g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), hasDerivDef_8 M ∈ k → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → MatrixLinearSizeNs M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = artin_galois_eq_lem_56 M c₀ τ c ∧ (x c : ℂ) = MatrixLinearSizeNs M τ c z / MatrixLinearSizeNs M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (MatrixLinearNs1568 g M) (MatrixLinearNs1568 g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, derivDef_10 M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * derivDef_10 M τ c₁ z w c
def IsHasDerivEventuallyPred4 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → ArtinGaloisNs1088 (g + r)) (h_step_hyp_11046 : ℕ → tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ absDef_574 g r) →
  (∀ j, δ (fun m => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m)) j : ℕ → ℂ) = (fun m => h_step_hyp_11046 m j : ℕ → ℂ)) →
  (∀ c c' m, h_step_hyp_11046 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : ArtinGaloisNs1088 (g + r), Δ.IsSymm ∧ tau_2 Δ = 0 ∧
    ∀ j, OptimalSubvarieties.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m + s • Δ)) j) (h_step_hyp_11046 m j) 0
def IsSumProdExistsPred6 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => (∀ T ∈ absDef_574 g r, ∀ (k : AlgClosureLoc10) (e : tensorLiouvilleDef_74 g r M → ℤ), hasDerivDef_8 M ∈ k →
    (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (injDef_100 S) = 0) →
      ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ absDef_574 g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (injDef_100 S) = 0
def MatrixDetStruct24 : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def core_arithmetic_ne_zero_lem_632 (N : ℕ) (τ : ArtinGaloisNs1088 g) (z : Fin g → ℂ) (I : Option (Fin g) → MatrixLinearNs1568 g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (MatrixLinearSizeNs N τ (I i) z) fun l =>
    deriv (fun s : ℂ => MatrixLinearSizeNs N τ (I i) (z + s • Pi.single l 1)) 0).det
def IsMvpolyPolyTotDegExistsPred42 : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ absDef_314 g, ∀ z, core_arithmetic_ne_zero_lem_632 N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ absDef_314 g, ∀ l : artinGaloisDef_1040 g → ℤ, WittSubspaceNs1056 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) → WittSubspaceNs1056 (core_arithmetic_ne_zero_lem_632 N τ (convex_measure_exists_lem_240 τ fun i => l i / M)) →
    (g + 2) * absDef_560 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) ≤ absDef_560 (core_arithmetic_ne_zero_lem_632 N τ (convex_measure_exists_lem_240 τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × MatrixLinearNs1568 g N) ℂ)), ∀ τ ∈ absDef_314 g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → artinGaloisDef_1040 g → ℝ, MvPolynomial.eval (fun v => wittSubspaceDef_1026 N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → artinGaloisDef_1040 g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => wittSubspaceDef_1026 N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def IsArtinGaloisEqPred142 : Prop := CardStruct → WittSubspaceWeightNs10 → PolynomialRingsNs994 → IsArtinGaloisMemPred42 → IsHasDerivEventuallyPred4 → IsMvpolyPolyTotDegExistsPred42 → IsFinrankExistsPred16
def IsArtinGaloisEqPred734 : Prop := CardStruct → IsFinrankExistsPred16 → PolynomialRingsNs994 → IsArtinGaloisMemPred42 → IsMvpolyPolyHasDerivEventuallyPred → IsMvpolyPolyAbsExistsPred4 → IsMatrixExpSumExistsPred → IsHasDerivEventuallyPred4 → IsSumProdExistsPred6 → MatrixDetStruct24 → IsMatrixLinearIffPred6 → IsFinrankExistsPred46

end OptimalSubvarieties.MatrixLinearNs1842
