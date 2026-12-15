import Proofs.TensorLiouville.OptimalSubvarietiesSub
import Proofs.AbelianHeights.MatrixLinearNs1842AlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev CombinatoricsGraphNs978 (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def IsMvpolyPolyCoeffNeZeroPred {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def injDef_100 (S : Matrix (Fin r) (Fin r) ℚ) (m : CombinatoricsGraphNs978 r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def PolynomialRingsNs2078 (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def IsCoreArithmeticExistsPred424 (𝔲 : Sub r) (X : ℝ) (T T' : ArtinGaloisNs1088 (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (zmodDef_96 T T') ∧ MatrixLinearNs466 𝔮 N ∧
    ∀ T₀ ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T, ∀ T'' ∈ absDef_574 g r, OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (zmodDef_96 T₀ T'') → T'' ∈ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T') T'
def IsCoreArithmeticExistsPred482 (𝔲 : Sub r) (B : ℕ) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∃ 𝔫, OptimalSubvarieties.ArtinGaloisNs1668 𝔫 T ∧ OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (tensorLiouvilleDef_70 𝔲 T) T ∧
  ¬ OptimalSubvarieties.submoduleAbsDef 𝔫 T ⊆ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T ∧ MatrixLinearNs466 𝔫 B
def WittSubspaceNs24 (M : ℕ) (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : CombinatoricsGraphNs978 r → ℤ) (c : Option (CombinatoricsGraphNs978 r) → MatrixLinearNs1568 g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * injDef_100 S m = 0) ∧
    (∀ o c', O.valuation (OptimalSubvarieties.co M T (o, c')) ≤ O.valuation (OptimalSubvarieties.co M T (o, c o))) ∧
    O.valuation (∏ m, (OptimalSubvarieties.co M T (some m, c (some m)) / OptimalSubvarieties.co M T (none, c none)) ^ χ m) ≠ 1
def MatrixLinearNs1586 (M : ℕ) (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) : Prop := ∃ (s : Finset (CombinatoricsGraphNs978 r)) (c : Option (CombinatoricsGraphNs978 r) → MatrixLinearNs1568 g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => injDef_100 S.1 m.1) ∧ OptimalSubvarieties.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, OptimalSubvarieties.co M T (some m, c (some m)) = OptimalSubvarieties.co M T (none, c none)
def IsCoreArithmeticMemPred42 (𝔲 : Sub r) (V : Set (ArtinGaloisNs1088 (g + r))) (p : ArtinGaloisNs1088 (g + r)) : Prop := ∀ T : ℂ → ArtinGaloisNs1088 (g + r), IsTensorLiouvilleMemPred8 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p
def PolynomialRingsNs1702 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) (y : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k) : Prop :=
  T ∈ absDef_574 g r ∧ hasDerivDef_8 M ∈ k ∧ ∀ i, (y i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i

def IsCoreArithmeticExistsPred514 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, MatrixLinearNs1586 M 𝔲 T ∧
  ∀ k : AlgClosureLoc10, hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ p) i ∈ k) → F.PolynomialRingsDegreesNs k.toSubfield c (OptimalSubvarieties.co M T)
def IsFinrankExistsPred46 : Prop := PolynomialRingsNs1928 fun g r M 𝔲 D => ∀ (E : AlgClosureLoc10) [NumberField E] V, F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : AlgClosureLoc10) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → hasDerivDef_8 M ∈ k →
    (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) → PolynomialRingsNs1702 M T k₁ y → MatrixLinearNs1586 M 𝔲 T → IsCoreArithmeticMemPred42 𝔲 V T → ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 T) t →
      ht y ≤ C * (discrFinrankLogDef_6 k + t + Module.finrank ℚ k)
def IsCoreArithmeticExistsPred458 (g r M : ℕ) (P : ArtinGaloisNs1088 (g + r) → ArtinGaloisNs1088 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y y', PolynomialRingsNs2078 𝔲 →
    PolynomialRingsNs1702 M T k y → PolynomialRingsNs1702 M T' k y' →
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred424 𝔲 (A ^ c) T T') ∧
    (ConvexMeasureNs1494 k (fun O => IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T')) O ∧ P T T' O ∧
      (T' ∉ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) T) ∨ WittSubspaceNs24 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ IsCoreArithmeticExistsPred482 𝔲 B T')
def IsCoreArithmeticEqPred714 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, IsCoreArithmeticExistsPred458 g r M fun _ _ _ => True
def IsFinrankExistsPred10 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, ∃ c : ℕ, ∀ (T : ArtinGaloisNs1088 (g + r)) (k : AlgClosureLoc10) [NumberField k] y, PolynomialRingsNs1702 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ OptimalSubvarieties.submoduleDef_14 T) ∧ MatrixLinearNs466 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def IsCoreArithmeticMemPred14 : Prop := PolynomialRingsNs1928 fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.Closed2 (absDef_574 g r) (F.IsMvpolyPolyCoeffExistsPred32 D.θ E) V → (∀ y ∈ E, σ y = y) → F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ p p' →
    D.CoreArithmeticNs78 V p' → D.CoreArithmeticNs78 V p
def IsCoreArithmeticEqPred1234 : Prop :=
  IsArtinGaloisExistsPred268 → IsTensorLiouvilleExistsPred28 → IsTensorLiouvilleMemPred4 → IsFinrankLePred20 → IsTensorLiouvilleExistsPred44 → IsCardExistsPred34 → IsCoreArithmeticMemPred14 → IsCoreArithmeticExistsPred514 → IsMatrixLinearEqPred1560 → IsFinrankExistsPred46 → IsCoreArithmeticEqPred714 → IsFinrankExistsPred10 → OptimalSubvarieties.IsMvpolyPolyFinrankExistsPred62 CoreArithmeticNs186

def IsValExistsPred86 (M : ℕ) (T : ArtinGaloisNs1088 (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : artinGaloisDef_1040 g → ℤ, ∃ c : MatrixLinearNs1568 g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (OptimalSubvarieties.co M T (none, c')) ≤ O.valuation (OptimalSubvarieties.co M T (none, c))
def IsCoreArithmeticEqPred2966 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, IsCoreArithmeticExistsPred458 g r M fun _ T' O => IsValExistsPred86 M T' O ∧ ¬ WittSubspaceNs24 M ⊥ T' O
def IsCoreArithmeticEqPred2464 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ r, IsCoreArithmeticExistsPred458 g r M fun _ T' O => IsValExistsPred86 M T' O

end OptimalSubvarieties.MatrixLinearNs1842
