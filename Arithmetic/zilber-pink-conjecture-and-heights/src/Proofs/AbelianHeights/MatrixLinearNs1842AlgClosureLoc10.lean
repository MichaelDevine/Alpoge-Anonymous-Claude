import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040
import Proofs.MatrixLinear.OptimalSubvarietiesClosed2

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev AlgClosureLoc10 := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := ArtinGaloisNs1088 g × (artinGaloisDef_1040 g → ℝ) × (Fin n → ℂ)
abbrev MatrixLinearNs1998 (g M n : ℕ) := (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) ⊕ (MatrixLinearNs1568 g M × MatrixLinearNs1568 g M) ⊕ Fin n
def sumDef_130 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def wittSubspaceDef_1026 (M : ℕ) (τ : ArtinGaloisNs1088 g) (p : artinGaloisDef_1040 g → ℝ) (c : MatrixLinearNs1568 g M) : ℂ := sumDef_130 τ (fun i => ((c i : ℕ) : ℚ) / M) (convex_measure_exists_lem_240 τ p)
def co (M : ℕ) (x : Y g n) : MatrixLinearNs1998 g M n → ℂ
  | .inl c => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x.1 c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x.1 c.2
  | .inr (.inl c) => wittSubspaceDef_1026 M x.1 x.2.1 c.1 / wittSubspaceDef_1026 M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def hasDerivDef_8 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev MatrixLinearNs2262 (g M n : ℕ) := MatrixLinearNs1568 g M ⊕ MatrixLinearNs1568 g M ⊕ Fin n
def IsMvpolyPolyWeightedHomogExistsPred36 {M : ℕ} (K : AlgClosureLoc10) (F : MvPolynomial (MatrixLinearNs2262 g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def IsMvpolyPolyIdealLePred6 {M : ℕ} (𝒢 : Set (MvPolynomial (MatrixLinearNs2262 g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ absDef_314 g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x.1) (Sum.elim (wittSubspaceDef_1026 M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def IsAbelianHeightsEqZeroPred18 (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', convex_measure_exists_lem_240 x.1 p' = convex_measure_exists_lem_240 x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure AbelianHeightsNs490 (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)
  v₀ : artinGaloisDef_1040 g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev AbelianHeightsNs490.IsMvpolyPolyExistsPred142 (D : AbelianHeightsNs490 g n) : Submodule ℝ (artinGaloisDef_1040 g → ℝ) := submoduleDef_192 ℝ (D.B : Set (artinGaloisDef_1040 g → ℚ))
abbrev AbelianHeightsNs490.MatrixLinearNs748 (D : AbelianHeightsNs490 g n) : Submodule ℂ (Fin n → ℂ) := submoduleDef_192 ℂ (D.L : Set (Fin n → ℚ))
def AbelianHeightsNs490.ConvexMeasureSitesNs2 (D : AbelianHeightsNs490 g n) : Prop := IsMatrixMatrixEqZeroPred2 D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def AbelianHeightsNs490.matrix_linear_prop_of_mvpoly_poly_lem_2 (D : AbelianHeightsNs490 g n) : Set (Y g n) := {x | x.1 ∈ IsAbsExistsPred6 D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.IsMvpolyPolyExistsPred142 ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.MatrixLinearNs748}
def submodule_lt_lem (x : Y g n) : Set (Y g n) := {x' | ∀ D : AbelianHeightsNs490 g n, D.ConvexMeasureSitesNs2 → x ∈ D.matrix_linear_prop_of_mvpoly_poly_lem_2 → x' ∈ D.matrix_linear_prop_of_mvpoly_poly_lem_2}
def AbelianHeightsNs490.CoreArithmeticNs2664 (D : AbelianHeightsNs490 g n) (N : ℕ) : Prop := SchemesCurvesNs30 (D.𝔥 : Set (AbelianHeightsNs14 g ℚ)) N ∧
  (∃ P : AbelianHeightsNs14 g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, combinatoricsGraphDef_32 P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, combinatoricsGraphDef_32 P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def ConvexMeasurePermNs (x : Y g n) (X : ℝ) : Prop := ∃ (D : AbelianHeightsNs490 g n) (N : ℕ), D.ConvexMeasureSitesNs2 ∧ D.matrix_linear_prop_of_mvpoly_poly_lem_2 = submodule_lt_lem x ∧ D.CoreArithmeticNs2664 N ∧ (N : ℝ) ≤ X
def AbelianHeightsNs490.ArtinGaloisNs2082 (D : AbelianHeightsNs490 g n) (x : Y g n) : Prop := D.ConvexMeasureSitesNs2 ∧ ArtinGaloisNs1668 D.𝔥 x.1 ∧ (∀ b ∈ D.IsMvpolyPolyExistsPred142, artinGaloisDef_132 x.1 *ᵥ b ∈ D.IsMvpolyPolyExistsPred142) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.IsMvpolyPolyExistsPred142
def AbelianHeightsNs490.absDef_526 (D : AbelianHeightsNs490 g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ submoduleAbsDef D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.IsMvpolyPolyExistsPred142 ∧ x'.2.2 - x.2.2 ∈ D.MatrixLinearNs748}
def mvpoly_poly_eq_lem_28 (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : MatrixLinearNs1998 g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ absDef_314 g ∧ co M x = ξ
def ConvexMeasureNs918 (M : ℕ) (X : ℝ) (ξ val_fld_48 : MatrixLinearNs1998 g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M val_fld_48 x' ∧
  ∃ (D : AbelianHeightsNs490 (g + g) (n + n)) (N : ℕ), D.ConvexMeasureSitesNs2 ∧ D.CoreArithmeticNs2664 N ∧ (N : ℝ) ≤ X ∧ mvpoly_poly_eq_lem_28 x x' ∈ D.matrix_linear_prop_of_mvpoly_poly_lem_2 ∧
    ∀ x'', mvpoly_poly_eq_lem_28 x x'' ∈ D.matrix_linear_prop_of_mvpoly_poly_lem_2 → x'' ∈ submodule_lt_lem x'
def IsAbelianHeightsExistsPred230 (M : ℕ) (𝒩 : Set (AbelianHeightsNs490 g n)) (ξ : MatrixLinearNs1998 g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.ArtinGaloisNs2082 x ∧
  D.absDef_526 x ⊆ submodule_lt_lem x ∧ ∃ x' ∈ D.absDef_526 x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def CoreArithmeticNs3204 (K : AlgClosureLoc10) (ξ : κ → ℂ) : Set (κ → ℂ) := {val_fld_48 | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ val_fld_48 = fun i => σ (ξ i)}
def ht {k : AlgClosureLoc10} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def discrFinrankLogDef_6 (k : AlgClosureLoc10) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def ArtinGaloisNs1728 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def ConvexMeasureNs1494 (k : AlgClosureLoc10) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def IsAbelianHeightsExistsPred94 (ξ val_fld_48 : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, ArtinGaloisNs1728 O σ ∧ val_fld_48 = fun i => σ (ξ i)
end
def ArtinGaloisNs2700 {M : ℕ} (ξ : MatrixLinearNs1998 g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def IsMvpolyPolyFinrankExistsPred62 : Prop := ∀ g n, ConvexMeasureNs412 fun M => ∀ (K : AlgClosureLoc10) [NumberField K] (𝒢 : Set (MvPolynomial (MatrixLinearNs2262 g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, IsMvpolyPolyWeightedHomogExistsPred36 K F) → ∃ (c κ : ℕ) (𝒩 : Set (AbelianHeightsNs490 g n)), 𝒩.Finite ∧ ∀ x ∈ IsMvpolyPolyIdealLePred6 𝒢, ∀ (k : AlgClosureLoc10) [NumberField k],
    (∀ i, co M x i ∈ k) → IsAbelianHeightsEqZeroPred18 (IsMvpolyPolyIdealLePred6 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({val_fld_48 ∈ CoreArithmeticNs3204 K (co M x) | ConvexMeasureNs918 M X (co M x) val_fld_48}.ncard : ℝ) ≤ C ε * X ^ ε) →
      ConvexMeasurePermNs x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ val_fld_48 ∈ CoreArithmeticNs3204 K (co M x), IsAbelianHeightsExistsPred230 M 𝒩 val_fld_48

def IsMatrixLinearEqPred1560 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : AlgClosureLoc10) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = CoreArithmeticNs3204 K ξ \ {ξ} →
  (∀ val_fld_48 ∈ T, ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → (∀ i, val_fld_48 i ∈ k') → ConvexMeasureNs1494 k' (IsAbelianHeightsExistsPred94 ξ val_fld_48) (lam val_fld_48)) →
    discrFinrankLogDef_6 k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ val_fld_48 ∈ T, lam val_fld_48
def MatrixLinearNs796 : Prop := ∀ g n, ConvexMeasureNs412 fun M => ∀ (K : AlgClosureLoc10) [NumberField K] (𝒢 : Set (MvPolynomial (MatrixLinearNs2262 g M n) ℂ)),
  (∀ F ∈ 𝒢, IsMvpolyPolyWeightedHomogExistsPred36 K F) → ∃ C : ℝ, ∀ x ∈ IsMvpolyPolyIdealLePred6 𝒢, ∀ (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1998 g M n → k) (t : ℝ), K ≤ k → hasDerivDef_8 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → IsAbelianHeightsEqZeroPred18 (IsMvpolyPolyIdealLePred6 𝒢) x → ConvexMeasureNs1494 k (ArtinGaloisNs2700 (co M x)) t → ht y ≤ C * (discrFinrankLogDef_6 k + t + Module.finrank ℚ k)
def IsAbelianHeightsExistsPred242 : Prop := ∀ g n, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (AbelianHeightsNs490 g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (val_fld_48 : MatrixLinearNs1998 g M n → ℂ) (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1998 g M n → k), x.1 ∈ absDef_314 g → hasDerivDef_8 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, val_fld_48 i ∈ k) →
    ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (co M x) val_fld_48 O ∧ (val_fld_48 ≠ co M x ∨ ArtinGaloisNs2700 val_fld_48 O)) (ht y / A + A ^ c) ∨
      IsAbelianHeightsExistsPred230 M 𝒩 val_fld_48 ∧ ConvexMeasureNs918 M (A ^ c) (co M x) val_fld_48
def MatrixLinearNs748 : Prop := ∀ g n, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1998 g M n → k),
  x.1 ∈ absDef_314 g → (∀ i, (y i : ℂ) = co M x i) → ConvexMeasurePermNs x ((Module.finrank ℚ k + ht y + 2) ^ c)
def IsAbelianHeightsEqPred1118 : Prop := IsMatrixLinearEqPred1560 → MatrixLinearNs796 → IsAbelianHeightsExistsPred242 → MatrixLinearNs748 → IsMvpolyPolyFinrankExistsPred62

def IsFinrankExistsPred16 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ C : ℝ, ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k),
  hasDerivDef_8 M ∈ k → (∀ c, (y c : ℂ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.2) → ht y ≤ C * (discrFinrankLogDef_6 k + Module.finrank ℚ k)
def IsAbelianHeightsExistsPred130 (σ : ℂ ≃+* ℂ) (τ τ' : ArtinGaloisNs1088 g) (u : ℕ → AbelianHeightsNs14 g ℤ) (p p' : artinGaloisDef_1040 g → ℝ) (c : ℕ → artinGaloisDef_1040 g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : artinGaloisDef_1040 g → ℤ,
    σ (sumDef_130 τ (fun i => (a i : ℚ) / N) (convex_measure_exists_lem_240 τ fun i => j * p i / N)) =
      s * sumDef_130 τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (convex_measure_exists_lem_240 τ' fun i => j * (p' i + c N' i) / N)
def IsAbelianHeightsExistsPred28 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → (∀ p, ∃ p' c, IsAbelianHeightsExistsPred130 σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, IsAbelianHeightsExistsPred130 σ τ τ' u p p' c → IsAbelianHeightsExistsPred130 σ τ τ' u q q' e → IsAbelianHeightsExistsPred130 σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : AbelianHeightsNs14 g ℤ) p p' c, artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 φ) = toR (combinatoricsGraphDef_32 φ) * artinGaloisDef_132 τ → CoreArithmeticNs2200 u u (combinatoricsGraphDef_32 φ) (combinatoricsGraphDef_32 φ') →
    IsAbelianHeightsExistsPred130 σ τ τ' u p p' c → IsAbelianHeightsExistsPred130 σ τ τ' u (toR (combinatoricsGraphDef_32 φ) *ᵥ p) (toR (combinatoricsGraphDef_32 φ') *ᵥ p') fun N => φ' *ᵥ c N
def IsAbelianHeightsMemPred (M : ℕ) (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) (p : artinGaloisDef_1040 g → ℝ) : Prop := ∀ c c', wittSubspaceDef_1026 M τ p c / wittSubspaceDef_1026 M τ p c' ∈ k
def IsAbelianHeightsExistsPred2 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ τ ∈ absDef_314 g, ∀ (k : AlgClosureLoc10) [NumberField k] (y : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k),
  hasDerivDef_8 M ∈ k → (∀ c, (y c : ℂ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.1 / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c.2) → ∃ (G : AddSubgroup (artinGaloisDef_1040 g → ℝ)) (q : (artinGaloisDef_1040 g → ℝ) → ℝ),
    (∀ p, IsAbelianHeightsMemPred M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k), (∀ c, (z c : ℂ) = wittSubspaceDef_1026 M τ p c.1 / wittSubspaceDef_1026 M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : AbelianHeightsNs14 g ℤ, artinGaloisDef_132 τ * toR (combinatoricsGraphDef_32 φ) = toR (combinatoricsGraphDef_32 φ) * artinGaloisDef_132 τ → ∀ p ∈ G, toR (combinatoricsGraphDef_32 φ) *ᵥ p ∈ G ∧
      q (toR (combinatoricsGraphDef_32 φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : artinGaloisDef_1040 g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end OptimalSubvarieties.MatrixLinearNs1842
