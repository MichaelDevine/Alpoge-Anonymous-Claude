module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic2.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous2 {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure PolynomialRingsNs1216 (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  polynomialRingsDef_106 : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent2 ρ x y → Interior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y

namespace PolynomialRingsNs1216
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ)

def IsAbelianHeightsEqZeroPred8 (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value_2 (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def IsMvpolyPolySumExistsPred : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 o x →
    ∀ D : Derivation k L L, (∀ a, ω.value_2 a o x D = 0) → ∀ l, D (x l) = 0

def Closed2 : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.IsAbelianHeightsEqZeroPred8 o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value_2 a o x D') - D' (ω.value_2 a o x D) = ω.value_2 a o x (⁅D, D'⁆ : Derivation k L L)

def WittSubspaceNs904 {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def IsPrimeSpectrumIdealNormIdealExistsPred14 {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def CoreArithmeticNs62 (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

def CoreArithmeticNs62.ConvexMeasureNs74 {ω : PolynomialRingsNs1216 ρ} {L : Type} [Field L] [Algebra k L] (P : ω.CoreArithmeticNs62 L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def CoreArithmeticNs62.ArtinGaloisNs2186 {ω : PolynomialRingsNs1216 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.CoreArithmeticNs62 L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure PolynomialRingsNs1508 where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.CoreArithmeticNs62 L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.CoreArithmeticNs62 L) x y, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.CoreArithmeticNs62 L) x y, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.CoreArithmeticNs62 L) x y z o o' h_step_hyp_44458, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y →
    ((group L).sub P Q).ConvexMeasureNs74 z → ω.IsAbelianHeightsEqZeroPred8 o x → ω.IsAbelianHeightsEqZeroPred8 o' y → ω.IsAbelianHeightsEqZeroPred8 h_step_hyp_44458 z →
      ∀ a (D : Derivation k L L), ω.value_2 a h_step_hyp_44458 z D = ω.value_2 a o x D - ω.value_2 a o' y D

def PolynomialRingsNs1508.CoreArithmeticNs62 {ω : PolynomialRingsNs1216 ρ} (_ : ω.PolynomialRingsNs1508) (L : Type) [Field L] [Algebra k L] : Type := ω.CoreArithmeticNs62 L

instance {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.CoreArithmeticNs62 L) :=
  G.group L

end PolynomialRingsNs1216

def Sized2 (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧ GeneratedCotangent.specialise θ q = p

def PolynomialRingsNs1504 (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : PolynomialRingsNs1216 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic2.V.EffectiveForm.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized2 g θ (ρ i)) ∧ ∀ a b l, Sized2 g θ (ω.c a b l)

def IsMvpolyPolyLogHeightEqZeroPred (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ ω : PolynomialRingsNs1216 ρ, ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    PolynomialRingsNs1504 g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → Interior ω.Λ z → ¬ ω.WittSubspaceNs904 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyCardLePred10 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, Sized2 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ →
      (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ) ∨
        logHeight z ≤ A g * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def coreArithmeticDef_1748 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred →
    ω.Closed2 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous2 σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.CoreArithmeticNs62 E),
      P.ConvexMeasureNs74 (fun l => algebraMap F E (z l)) → P.ArtinGaloisNs2186 σ →
      (∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ) ∨
        logHeight z ≤ A * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def MvpolyPolyStruct302 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (G : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), Homogeneous2 σ →
    ∀ Γ : AddSubgroup (G.CoreArithmeticNs62 E), Γ.FG →
      ∃ s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)), ∀ P, (P ∈ Γ ∧ P.ArtinGaloisNs2186 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def IsAbelianHeightsEqPred956 : Prop := MvpolyPolyStruct302 fun Λ => ∀ b, Λ b = ∅

def IsClosedIffPred : Prop := MvpolyPolyStruct302 fun _ => True

end Corollaries.LogCotangent
