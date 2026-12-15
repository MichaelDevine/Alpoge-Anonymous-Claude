import Proofs.PolynomialRings.OneLead
import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94Part2
import Proofs.WittSubspace.OneSymbolsIdealNormIdeal
import Proofs.PolynomialRings.PolynomialRingsNs70CutOutInPart2
import Proofs.CoreArithmetic.RelativeFormRelativeAtPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.V.WittSubspaceNs48 (IsWittSubspacePropPred52)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F : Type} [Field F] [NumberField F]

def order (w : FinitePlace F) (x : F) : ℤ := -WithZero.log (w.maximalIdeal.valuation F x)

def IsIdealNormIdealMatrixExistsPred {ι : Type} (w : FinitePlace F) (x v : ι → F) : Prop :=
  ∃ c : F, w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ ∀ l, w (v l / x l - c * order w (x l)) ≤ 1

def IsInfPlaceFinPlaceFinrankExistsPred4 {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → F) (V : Matrix σ ι F)
    (G : ℝ) : Prop :=
  ∃ (S : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
      (∀ w ∉ S, o w = 0) ∧
    finrank ℚ F * G ≤ ∑ w ∈ S, o w + ∑ w : InfinitePlace F, w.mult * o' w ∧ ∀ C : Matrix σ σ F,
        C.det ≠ 0 →
      (∀ w, (∀ a, IsIdealNormIdealMatrixExistsPred w x ((C * V) a)) → o w ≤ -Real.log (w C.det)) ∧
      ∀ w : InfinitePlace F, (∀ a l, w ((C * V) a l / x l) ≤ 1) → o' w ≤ -Real.log (w C.det)

def height_2 {γ : Type} [Fintype γ] (c : γ → F) : ℝ := 1 + ∑ k, ht (c k)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) (c : 𝓛.γ → F)

def IsMatrixDerivSumEqZeroPred (x v : σ ⊕ Fin r → F) : Prop :=
  ∀ i, ∑ l, abelianHeightsDef_36 c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure ArtinGaloisNs1958 (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, abelianHeightsDef_36 c x (𝓛.ρ i) = 0
  prop_fld_1786 : aeval x (matrixDetDerivDef fun i => subst c (𝓛.ρ i)) ≠ 0
  etale : IsMvpolyPolyPropPred238 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, IsMatrixDerivSumEqZeroPred 𝓛 c x (V i)
  submodule_exists_of_sum_prod_lem : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  prop_fld_1704 : ∀ k, IsMatrixDerivSumEqZeroPred 𝓛 c x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, abelianHeightsDef_36 c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def CombinatoricsGraphNs10 {s r' : ℕ} {ι : Type} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r') ι F)
    (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def PolynomialRingsNs74 {r' : ℕ} (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
    (Λ : ℝ) : Prop :=
  (∀ b, IsMatrixDerivSumEqZeroPred 𝓛 c x (ν b)) ∧ (∀ z : σ → F, ∃ y y', ∀ i, z i =
      (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m : 𝓞 F, m ≠ 0 ∧ logHeightFinrankDef_2 m ≤ Λ ∧ (∀ w : FinitePlace F, CombinatoricsGraphNs10 x A ν fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, CombinatoricsGraphNs10 x A ν fun t => w t ≤ Real.exp Λ

def MatrixMatrixStruct2 (x : σ ⊕ Fin r → F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) F),
      card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) ∧
        PolynomialRingsNs74 𝓛 c x A ν Λ

def matrixDef_466 {ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → F) (V : Matrix σ ι F)
    (A : Matrix (Fin s') ι F)
    (ν : Matrix (Fin r') ι F) : WittSubspaceNs788 ι s s' r' F :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

def coreArithmeticDef_68 (u : Bool × Bool → Fˣ) (b : Bool) (y : F × F × ℤ × ℤ) : F :=
  y.1 / y.2.1 * (u (false, b) : F) ^ y.2.2.1 * (u (true, b) : F) ^ y.2.2.2
end Defs

def WittSubspaceNs546 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ]
  (r r' s K k D W l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c : 𝓛.γ → F) (ε : Fin s ≃ σ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F)
  (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (J Λ : ℝ), 0 < r →
      s + r ≤ K → 0 < k → l' ≤ D →
  D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤ l' → ArtinGaloisNs1958 𝓛 c x V A → PolynomialRingsNs74 𝓛 c x A ν Λ →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * (finrankLogDef_14 F + Λ) ≤ J → ∑ l, ht (x l) ≤ K * J →
      IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) →
  let z := matrixDef_466 ε x V A ν
  ∃ (u : Bool × Bool → Fˣ) (inf_place_fld_8 : InfinitePlace F → ComplexAnalyticNs64 σ s 𝓛.s r)
      (κ₁ : FinitePlace F → ComplexAnalyticNs64 σ s 𝓛.s r),
    (∀ b, ht (u b : F) ≤ (6 * K + 1) * J) ∧ (∀ κ ∈ Set.range inf_place_fld_8 ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace F) i, w (coreArithmeticDef_68 u (inf_place_fld_8 w).real ((inf_place_fld_8 w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace F) i, w (coreArithmeticDef_68 u (κ₁ w).real ((κ₁ w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (fun κ : ComplexAnalyticNs64 σ s 𝓛.s r => coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_534 z D W l')) inf_place_fld_8 κ₁

variable (a : ℕ) (G : ℕ → ℕ)

def MatrixTotDegStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ γ' : Type) [Fintype σ]
    [DecidableEq σ] [Fintype γ']
  (s r r' δ g D W l' : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (Λ : ℝ), 0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤
      a ^ 3 → 𝓛.PolynomialRingsNs10 g →
  card γ' ≤ g → (∀ k, ht (c' k) ≤ Λ) → (∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) →
      ArtinGaloisNs1958 𝓛 c₀ x V A →
  PolynomialRingsNs74 𝓛 c₀ x A ν Λ → (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (IsMvpolyPolyExistsPred246 (G g) (G g * (height_2 c₀ + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : ArtinGaloisNs80 γ 𝓛.s Φ Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → F) (j : 𝓛.γ → γ) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (ϑ : F) (v : Φ → F), CoreArithmeticModelNs (G g) 𝓜 I ∧
        𝒩.classes.PolynomialRingsNs10 (G g) ∧
    MatrixLinearNs402 I c ∧ (∀ k, ht (c k) ≤ G g * (height_2 c₀ + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), MatrixLinearNs402 I c'' →
        IsWittSubspacePropPred52 𝓜 c'' T Θ v' →
      𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    IsWittSubspacePropPred52 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, ht (v f) ≤ G g * (height_2 c₀ + Λ + ∑ l, ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = matrixDef_466 ε x V A ν ∧
    ∀ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 (matrixDef_466 ε x V A ν) W → κ ∈ Set.range 𝒩.artin_galois_eq_lem_7100

def TotDegSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ]
    [DecidableEq σ] (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r)
  (c : 𝓛.γ → F) (K k δ l y g Q : ℕ) (x : σ ⊕ Fin r → F) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k →
      card σ + r ≤ K →
  (∀ i, (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.PolynomialRingsNs10 g → ArtinGaloisNs1958 𝓛 c x V A →
      MatrixMatrixStruct2 𝓛 c x A g Λ →
  (Q + 2) ^ G g * (height_2 c + Λ + mvpolyPolyIdealDef_30 (G g) F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) →
    IsMvpolyPolyExistsPred246 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def SumStruct158 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L Q s r : ℕ)
    (𝓛 : PolynomialRingsNs116 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K → 𝓛.s = s →
      𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) →
  ArtinGaloisNs1958 𝓛 c x V A → ((Q + 2) ^ 2 ^ 2 ^ wittSubspaceDef_372 K k L : ℕ) *
      (height_2 c + mvpolyPolyIdealDef_30 (2 ^ 2 ^ wittSubspaceDef_372 K k L) F) ≤ J →
  ∑ l, ht (x l) ≤ K * J → IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) →
      IsMvpolyPolyExistsPred246 (2 ^ 2 ^ wittSubspaceDef_372 K k L) (J / (Q + 1)) (x ∘ .inl)

def IsWittSubspaceEqPred436 : Prop := ArtinGaloisNs3092 → InfPlaceFinrankLogStruct2 → WittSubspaceNs546
def IsWittSubspaceEqPred100 : Prop := CombinatoricsGraphNs518 → IsCoreArithmeticLePred296 → ∀ a G G', WittSubspaceNs66.CoreArithmeticNs24 a G G' → IsMvpolyPolySumNeZeroPred8 a G →
    MatrixTotDegStruct a G'
def IsWittSubspaceEqPred904 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → WittSubspaceNs546 → IsMvpolyPolyIdealEqPred28 → ∀ a G G',
    WittSubspaceNs66.CoreArithmeticNs24 a G G' →
  MatrixTotDegStruct a G → IsInfPlaceFinPlaceFinrankLePred12 a G → TotDegSumStruct a G'
def AbelianHeightsAlgebraNs : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → (∀ a, TotDegSumStruct a (artinGaloisDef_40 a 8)) → SumStruct158

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open Polynomial NumberField Module Arithmetic2.One Arithmetic2.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def coeffDef_90 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def matrixLinearDef_792 (x₀ : F) : ℝ := ht x₀ - logarithmicRadical x₀ - discrFinrankLogDef_4 F

variable {k} {d : ℕ}

def MatrixLinearNs108 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((sumDef_18 (coeffDef_90 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀
      (derivative (hasseDeriv μ (sumDef_18 (coeffDef_90 k d x₀))))

def IsMvpolyPolyCoeffEqZeroPred2 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ linearRecurrenceDef_122 γ, PowerSeries.coeff 0 f = 0 → f = 0

def polynomialRingsDef_630 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def IsMvpolyPolyFinPlaceExistsPred {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k)
    (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 →
        MvPolynomial.aeval γ (ξ i) = 0

def LiesOver2 (P : FinitePlace F) (w : FinitePlace k) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def CoreArithmeticNs138 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ wittSubspaceDef_38 d ∧
  (∀ i, V.EffectiveForm.Bounded2 (wittSubspaceDef_38 d) (ξ i)) ∧
      ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 →
        x₀ ≠ 1 →
    LinearIndependent k v.row → IsMvpolyPolyFinPlaceExistsPred ξ (coeffDef_90 k d x₀) v →
    IsInfPlaceFinPlaceFinrankExistsPred4 (fun i : {i // MvPolynomial.aeval (coeffDef_90 k d x₀) (ξ i) ≠ 0} =>
        MvPolynomial.aeval (coeffDef_90 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (coeffDef_90 k d x₀)
          (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d)

def PrimeCoeffNatDegStruct2 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n →
      g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ coeffAbsDef n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (coeffDef_40 s) ≤ 1) → q.Prime → d < q →
      IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ coeffAbsDef n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (coeffDef_40 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (coeffDef_40 x - ρ * e) < 1

def FinrankCoeffProdStruct : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L))
      (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) u γ → ∃ η : Fin d →
      PowerSeries L,
    sumDef_18 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (MatrixLinearNs108 x₀ u)

def ArtinGaloisNs2506 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k),
      finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f)) ≤ 1) →
    w (MatrixLinearNs108 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (MatrixLinearNs108 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 →
          (∀ f ∈ 𝒮, MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (coeffDef_90 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 →
              w (MatrixLinearNs108 x₀ u) < 1

def FinrankLinIndepMatrixStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row →
      (∀ b, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (MatrixLinearNs108 x₀ (v b))).det

def WittSubspaceNs834 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ),
      (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W =
        finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def WittSubspaceNs342 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), LiesOver2 P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤
        finrank ℚ F * discrFinrankLogDef_4 F

def WittSubspaceNs200 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def FinPlaceIdealNormIdealStruct : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (IsLogPrimeEqPred : FinitePlace F → ℝ),
      (∀ P ∉ s, IsLogPrimeEqPred P = 0) ∧
    ∑ P ∈ s, IsLogPrimeEqPred P ≤ finrank ℚ F * (logarithmicRadical x₀ + discrFinrankLogDef_4 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), LiesOver2 P w →
      (∀ t : k, ∃ γ, IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (t • u) γ) → w c ≤
          Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
          MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
        w (polynomialRingsDef_630 (coeffDef_90 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f)) ≤ 1) →
      P (MatrixLinearNs108 x₀ u) ≤ Real.exp (IsLogPrimeEqPred P) * min (P x₀) (P (1 - x₀))

def MvpolyPolyFinrankStruct44 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d →
      x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ,
      IsMvpolyPolyCoeffEqZeroPred2 (coeffDef_90 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ linearRecurrenceDef_122 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (coeffDef_90 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (coeffDef_90 k d x₀) f ∧
      ∀ b, V b l / x l = polynomialRingsDef_630 (coeffDef_90 k d x₀) (v b) f) →
  IsInfPlaceFinPlaceFinrankExistsPred4 x V (s * matrixLinearDef_792 x₀ - wittSubspaceDef_38 d)

def IsWittSubspaceEqPred1474 : Prop := ProdStruct6 → CoeffNatDegProdStruct → CombinatoricsGraphNs658 → PrimeCoeffNatDegStruct2
def CombinatoricsGraphNs50 : Prop := PolynomialRingsNs2050 → CoeffNatDegProdStruct → FinrankCoeffProdStruct
def PolynomialRingsNs794 : Prop := PolynomialRingsNs2050 → FinrankCoeffProdStruct → PrimeCoeffNatDegStruct → CoeffNatDegStruct4 →
    PrimeCoeffNatDegStruct2 → ArtinGaloisNs2506
def MatrixLinearNs548 : Prop := FinrankCoeffProdStruct → FinrankLinIndepMatrixStruct
def IsWittSubspaceEqPred60 : Prop := ArtinGaloisNs2506 → WittSubspaceNs342 → FinPlaceIdealNormIdealStruct
def IsWittSubspaceEqPred1454 : Prop := ArtinGaloisNs2506 → FinrankLinIndepMatrixStruct → WittSubspaceNs834 → WittSubspaceNs200 → FinPlaceIdealNormIdealStruct → MvpolyPolyFinrankStruct44
def PolynomialRingsNs228 : Prop := PolynomialRingsNs2050 → MvpolyPolyFinrankStruct44 → CoreArithmeticNs138

end Arithmetic2.RelativeForm

end

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.AllDegreesForm
  Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def IsMvpolyPolyPropPred234 : Prop := IsMvpolyPolyPropPred238 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsDerivSumMatrixEqZeroPred (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop :=
  (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def PolynomialRingsStruct82 : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k)
    (a : Fin d → k),
  IsMvpolyPolyPropPred234 𝓛 c a → ∃ v, IsDerivSumMatrixEqZeroPred 𝓛 c a v

def PolynomialRingsNs1140 : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι)
    (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  IsMvpolyPolyPropPred238 T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T,
        aeval γ (ρ i) = 0

def IsCardExistsPred100 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a → IsMvpolyPolyExistsPred246 g h (a ∘ 𝓛.e) →
      ∃ (h_step_hyp_10992 : PolynomialRingsNs116 (Fin d) 0) (c' : h_step_hyp_10992.γ → k),
    h_step_hyp_10992.PolynomialRingsNs10 ((g + 2) ^ (d + 3)) ∧ IsMvpolyPolyPropPred234 h_step_hyp_10992 c' a ∧ h_step_hyp_10992.s + 1 = 𝓛.s ∧ height_2 c' ≤
        height_2 c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def SumStruct66 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0)
    (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height_2 c

def MvpolyPolyMatrixStruct8 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ)
    (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b →
      𝓛.PolynomialRingsNs10 g → IsMvpolyPolyPropPred234 𝓛 c a →
  IsDerivSumMatrixEqZeroPred 𝓛 c a v → (∀ i, Bounded2 g (ξ i)) → IsMvpolyPolyExistsPred246 (G g) (G g * height_2 c) (a ∘ 𝓛.e) ∨
      IsMvpolyPolyFinPlaceExistsPred ξ a v

def MvpolyPolyMatrixStruct52 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : PolynomialRingsNs116 (Fin d) 0)
    (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤
      g → 𝓛.PolynomialRingsNs10 g →
  IsMvpolyPolyPropPred234 𝓛 c a → IsDerivSumMatrixEqZeroPred 𝓛 c a v → (∀ i, Bounded2 e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (h_step_hyp_10992 : PolynomialRingsNs116 (Fin 𝓛.s) r) (c' : h_step_hyp_10992.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ h_step_hyp_10992.s = 𝓛.s ∧
        h_step_hyp_10992.PolynomialRingsNs10 (2 * g + 1) ∧
    height_2 c' = height_2 c ∧ ArtinGaloisNs1958 h_step_hyp_10992 c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ x l = aeval a P

def MvpolyPolyFinrankStruct4 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (coeffDef_90 k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), Bounded2 e P → ht (aeval (coeffDef_90 k d x₀) P) ≤
        e * d ^ 2 * (ht x₀ + 1) + e

def IsMatrixLePred4 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ]
    (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → IsInfPlaceFinPlaceFinrankExistsPred4 (x ∘ f) (V.submatrix id f) g →
      IsInfPlaceFinPlaceFinrankExistsPred4 x V g'

def AbelianHeightsNs122 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : PolynomialRingsNs116 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.PolynomialRingsNs10 (2 ^ 2 ^ L) →
  IsMvpolyPolyPropPred234 𝓛 c (coeffDef_90 k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ matrixLinearDef_792 x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L : ℕ) * (height_2 c + mvpolyPolyIdealDef_30 (2 ^ 2 ^ abelianHeightsDef_446 d n L) k) ≤ ht x₀ →
  IsMvpolyPolyExistsPred246 (2 ^ 2 ^ abelianHeightsDef_446 d n L) (ht x₀ / (Q + 1)) (coeffDef_90 k d x₀ ∘ 𝓛.e)

def mvpolyPolyDef_6 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => artinGaloisDef_40 d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ abelianHeightsDef_446 d n L + 1) ^ d * mvpolyPolyDef_6 d n s
                  (abelianHeightsDef_446 d n L + d + 3) + 2) ^ 2 ^ 2 ^ abelianHeightsDef_446 d n L

def polynomialRingsDef_342 (d n : ℕ) : ℕ := 2 * mvpolyPolyDef_6 d n d (d + n + 2)
def polynomialRingsDef_644 (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => abelianHeightsDef_446 d n L + d + 3)^[d] (d + n + 2)

def IsWittSubspaceEqPred1272 : Prop := PolynomialRingsNs70.CutOutInWeight → IsCardExistsPred100
def AbelianHeightsNs42 : Prop := ∀ b G G', WittSubspaceNs66.CoreArithmeticNs24 b G G' → Lang.AbelianHeightsNs158 G → PolynomialRingsNs1758 b G →
    SumStruct66 b G'
def PolynomialRingsNs902 : Prop := PolynomialRingsNs1140 → ∀ b G G', WittSubspaceNs66.CoreArithmeticNs24 b G G' → IsSumLePred28 G →
    PolynomialRingsNs1758 b G →
  MvpolyPolyMatrixStruct8 b G'
def MatrixLinearNs1966 : Prop := WittSubspaceStruct50 → IsCoreArithmeticLePred296 → PolynomialRingsStruct82 →
    (∀ d, MvpolyPolyMatrixStruct8 d (artinGaloisDef_40 d 3)) → MvpolyPolyMatrixStruct52 →
  MvpolyPolyFinrankStruct4 → IsMatrixLePred4 → CoreArithmeticNs138 → SumStruct158 → AbelianHeightsNs122
def AbelianHeightsNs386 : Prop := WittSubspaceStruct50 → IsCardExistsPred100 → (∀ d, SumStruct66 d (artinGaloisDef_40 d 3)) →
    MvpolyPolyFinrankStruct4 → AbelianHeightsNs122 →
  ∀ d n : ℕ, RelativeAt d n (polynomialRingsDef_342 d n) (polynomialRingsDef_644 d n)
def IsPolynomialRingsLePred50 : Prop := IsCoreArithmeticLePred296 → ∀ d n : ℕ,
  polynomialRingsDef_342 d n ≤ tower 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  polynomialRingsDef_644 d n ≤ tower 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end Arithmetic2.RelativeForm

end
