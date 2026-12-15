import Proofs.AbelianHeights.AbelianSettingMvpolyPolyPred190
import Proofs.WittSubspace.LogCotangentMvpolyPolyPred22

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Corollaries.GeneratedCotangent Arithmetic2.V.EffectiveForm

namespace AbelianVariety.WittSubspaceNs1084
variable {K : Ground} {A : AbelianVariety K} {r : ℕ} (c : A.WittSubspaceNs1084 (r + 1))

def PolynomialRingsNs1340 (g : ℕ) (θ : K) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧ Exceptional g (fun _ : Unit => θ) ∧
    ∃ (m n : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K), m + n + r ≤ g ∧ Homogeneous2 ρ ∧
      (∀ i, Sized2 g θ (ρ i)) ∧ (∀ j l, ∃ q, Bounded2 g q ∧
        aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l) ∧ c.IsMvpolyPolyPropPred190 Set.univ law ∧
      ∀ (f : MvPolynomial (Fin (r + 1)) K) (e : ℕ), f.IsHomogeneous e →
        ((∀ P y, c.SchemesCurvesNs798 P y → aeval y f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ))

def IsMvpolyPolyPropPred158 (a : ℕ) (H : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2))) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra Algebraic2 L) (o : Fin (r + 1)) (b : Fin (r + 1) → L)
    (T : Finset (Fin (r + 1))), b o = 1 ∧ AlgebraicIndependent Algebraic2 (fun t : T => b t) ∧
    (∀ l, AlgOfSize a (fun t : T => b t) (b l)) ∧ ∀ P y, c.SchemesCurvesNs798 P y → (P ∈ H ↔
      ∀ (q : MvPolynomial (Fin (r + 1)) Algebraic2) (e : ℕ), q.IsHomogeneous e → aeval b q = 0 → aeval y q = 0)

end AbelianVariety.WittSubspaceNs1084

def IsMvpolyPolyNeZeroPred32 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground) [NumberField K] (θ : K) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)), c.PolynomialRingsNs1340 g θ →
    ∀ (κ : Type) (σ : κ → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F : Ground) [NumberField F], K ≤ F → ∀ (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (x : Fin (r + 1) → Algebraic2) (n : ℕ)
      (z : Fin (r + 1) → F), c.SchemesCurvesNs798 P x → (∀ i, aeval x (σ i) = 0) → n ≠ 0 →
      c.SchemesCurvesNs798 (P ^ n) (fun l => z l) → ∃ (H : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)))
        (Q : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (F' : Ground) (_ : NumberField F') (y : Fin (r + 1) → F'),
        c.IsMvpolyPolyPropPred158 (α (g + finrank ℚ F)) H ∧ F ≤ F' ∧ c.SchemesCurvesNs798 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧
        (∀ b ∈ H, ∀ w, c.SchemesCurvesNs798 (Q * b) w → ∀ i, aeval w (σ i) = 0) ∧
        finrank ℚ F' ≤ α (g + finrank ℚ F) ∧ logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyExistsPred144 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground) [NumberField K] (θ : K) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)), c.PolynomialRingsNs1340 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized2 g θ (σ i)) → ∀ (F : Ground) [NumberField F] (h : K ≤ F) (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2))
      (z : Fin (r + 1) → F), c.SchemesCurvesNs798 P (fun l => z l) → (∃ i, eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i) ≠ 0) →
      ∀ V : Finset (FinitePlace F), IsFinrankSumExistsPred e z (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) V ≤
        (1 / (g + 1) : ℝ) * logHeight z + α g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyExistsPred180 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground) [NumberField K] (θ : K) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)), c.PolynomialRingsNs1340 g θ →
    ∀ (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → Sized2 g θ s →
    (∃ P y, c.SchemesCurvesNs798 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.SchemesCurvesNs798 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.SchemesCurvesNs798 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized2 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.SchemesCurvesNs798 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground) [NumberField F] (h : K ≤ F)
      (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.SchemesCurvesNs798 P (fun l => z l) →
      (∃ H : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.SchemesCurvesNs798 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ abelianHeightsDef_184 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyClosedExistsPred2 (α : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (K : Ground) [NumberField K] (θ : K) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)), c.PolynomialRingsNs1340 g θ →
    ∀ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), n ≤ g → (∀ i, (σ i).IsHomogeneous e) →
    (∀ i, Sized2 g θ (σ i)) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.SchemesCurvesNs798 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∃ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), Sized2 (α g) θ q ∧ q.IsHomogeneous m ∧
      (∃ P y, c.SchemesCurvesNs798 P y ∧ aeval y q ≠ 0) ∧ ∀ (F : Ground) [NumberField F] (h : K ≤ F)
      (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (z : Fin (r + 1) → F), c.SchemesCurvesNs798 P (fun l => z l) →
      (∃ H : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)), Infinite H ∧
        ∀ b ∈ H, ∀ y, c.SchemesCurvesNs798 (P * b) y → aeval y q = 0) ∨
        (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyExistsPred256 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K), ∃ g θ, c.PolynomialRingsNs1340 g θ ∧ ∀ i, Sized2 g θ (σ i)

end AbelianSetting
