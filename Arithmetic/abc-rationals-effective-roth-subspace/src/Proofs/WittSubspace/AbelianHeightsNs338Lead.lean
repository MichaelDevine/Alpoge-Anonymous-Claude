import Proofs.AbelianHeights.WittSubspaceNs138PolynomialRingsNs116

section

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial NumberField PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V
    PolynomialRingsNs1930.WittSubspaceNs138
  Arithmetic2.V.EffectiveForm
open Fintype (card)

section FinrankStruct144
variable {ι S : Type} [CommRing S] {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι)

def lead (i : Fin (n + 1)) : S := (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)).det

def mvpolyPolyMvpolyDef (i : Fin n) (l : ι) : S := lead M (Function.update τ i l) i.succ
end FinrankStruct144

def MatrixStruct32 : Prop := ∀ (L ι : Type) [Field L] (w : AbsoluteValue L ℝ) (n : ℕ)
  (M : Matrix ι (Fin n) L) (τ₀ : Fin n ≃ ι), lead M τ₀ (Fin.last n) ≠ 0 → ∃ τ : Fin n ≃ ι,
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i : Fin n, (∀ l, w (mvpolyPolyMvpolyDef M τ i l) ≤ w (lead M τ i.succ)) ∧ ∀ B : ℝ,
      (∀ l, w (M l i) ≤ B) → w (lead M τ i.succ) ≤ 2 ^ n * B * w (lead M τ i.castSucc) ∧
        (IsNonarchimedean w → w (lead M τ i.succ) ≤ B * w (lead M τ i.castSucc))

def MatrixSumStruct2 : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L) (τ : Fin n → ι)
  (i : Fin n), lead M τ i.castSucc ≠ 0 → ∃ c : Fin n → L, c i = 1 ∧ (∀ j, i < j → c j = 0) ∧
    ∀ l, mvpolyPolyMvpolyDef M τ i l = lead M τ i.castSucc * ∑ j, M l j * c j

structure WittSubspaceNs788 (ι : Type) (s s' r' : ℕ) (S : Type) where
  x : ι → S
  V : ι → Fin s → S
  A : ι → Fin s' → S
  ν : ι → Fin r' → S

def WittSubspaceNs788.map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : WittSubspaceNs788 ι s s' r' S) :
    WittSubspaceNs788 ι s s' r' S' :=
  ⟨fun l => f (z.x l), fun l a => f (z.V l a), fun l a => f (z.A l a), fun l a => f (z.ν l a)⟩

def matrixDef_466 {σ ι : Type} {s s' r' : ℕ} (ε : Fin s → σ) (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (A : Matrix (Fin s') ι ℚ)
    (ν : Matrix (Fin r') ι ℚ) : WittSubspaceNs788 ι s s' r' ℚ :=
  ⟨x, fun l a => V (ε a) l / x l, fun l a => A a l / x l, fun l a => ν a l / x l⟩

structure ComplexAnalyticNs64 (σ : Type) (s s' r : ℕ) where
  kind : Fin 3
  real : Bool
  e : σ ⊕ Fin r → ℤ
  i₀ : σ ⊕ Fin r
  τ : Fin (s + r) ≃ σ ⊕ Fin r
  B : Fin s' → σ ⊕ Fin r

namespace ComplexAnalyticNs64
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : ComplexAnalyticNs64 σ s s' r) {S : Type}
  [CommRing S]
  (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)

def IsLinearRecurrenceEqZeroPred (W : ℕ) : Prop := (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧
    (κ.kind = 1 → κ.e κ.i₀ ≠ 0)

def artin_galois_exists_lem_16 (D W : ℕ) : ℕ := ![0, D + 2 * ∑ l, (κ.e l).natAbs, W + ∑ l, (κ.e l).natAbs] κ.kind

def forms : Matrix (σ ⊕ Fin r) (Fin (s + r)) S := fun l c =>
  let col := fun l => Fin.append (z.V l) (fun j => if l = .inr j then (1 : S) else 0) c
  if κ.kind = 1 ∧ l ≠ κ.i₀ then κ.e κ.i₀ * col l - κ.e l * col κ.i₀ else col l

def wittSubspaceDef_14 (i : Fin (s + r + 1)) : S := lead (κ.forms z) κ.τ i

def ArtinGaloisStruct12 : S := (Matrix.of fun i j => z.A (κ.B i) j).det

def polynomialRingsDef_106 (i : ℕ) : ℤ := if κ.kind = 1 ∧ (κ.τ.symm κ.i₀ : ℕ) < i then 1 else 0

def wittSubspaceDef_20 : ArtinGaloisNs64 (σ ⊕ Fin r) r' r → S × S × ℤ × ℤ
  | .inl (.inl (.inl none)) => (1, 1, 1, 0)
  | .inl (.inl (.inl (some l))) => (z.x l, 1, -κ.e l, 0)
  | .inl (.inl (.inr l)) => (1, z.x l, κ.e l + if κ.kind = 2 then 1 else 0, 0)
  | .inl (.inr (none, .inl _)) => (0, 1, 0, 0)
  | .inl (.inr (some l, .inl a)) => ((if κ.kind = 1 then (κ.e κ.i₀ : S) else 1) *
      lead (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a))
        (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _), κ.ArtinGaloisStruct12 z, 0, 1)
  | .inl (.inr (none, .inr j)) => (if κ.kind =
                                    1 then mvpolyPolyMvpolyDef (κ.forms z) κ.τ (j.natAdd s) κ.i₀ else 0,
      κ.wittSubspaceDef_14 z (j.natAdd s).succ, 1 - κ.polynomialRingsDef_106 (s + j + 1), 0)
  | .inl (.inr (some l, .inr j)) => (if κ.kind = 1 ∧ l =
                                      κ.i₀ then 0 else mvpolyPolyMvpolyDef (κ.forms z) κ.τ (j.natAdd s) l,
      κ.wittSubspaceDef_14 z (j.natAdd s).succ, κ.polynomialRingsDef_106 (s + j) - κ.polynomialRingsDef_106 (s + j + 1), 0)
  | .inr none => (1, 1, 0, 1)
  | .inr (some j) => (κ.wittSubspaceDef_14 z (j.natAdd s).succ,
                       (if κ.real then 2 ^ (s + r) else 1) * κ.wittSubspaceDef_14 z (j.natAdd s).castSucc,
      κ.polynomialRingsDef_106 (s + j + 1) - κ.polynomialRingsDef_106 (s + j), 0)

def wittSubspaceDef_534 (D W l' : ℕ) : S × S × ℤ × ℤ :=
  ((∏ l, z.x l) ^ D * κ.wittSubspaceDef_14 z (Fin.last _) ^ l', κ.wittSubspaceDef_14 z ⟨s, by omega⟩ ^ l',
    l' * (κ.polynomialRingsDef_106 (s + r) - κ.polynomialRingsDef_106 s) - κ.artin_galois_exists_lem_16 D W, -(card (σ ⊕ Fin r) * (D + 1) : ℕ))

def Regular2 (W : ℕ) : Prop := κ.IsLinearRecurrenceEqZeroPred W ∧ IsUnit (κ.ArtinGaloisStruct12 z) ∧ ∀ i, IsUnit (κ.wittSubspaceDef_14 z i)
end ComplexAnalyticNs64

def coreArithmeticDef_68 (u : Bool × Bool → ℚˣ) (b : Bool) (y : ℚ × ℚ × ℤ × ℤ) : ℚ :=
  y.1 / y.2.1 * (u (false, b) : ℚ) ^ y.2.2.1 * (u (true, b) : ℚ) ^ y.2.2.2

def WittSubspaceNs546 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r r' s K k D W l' : ℕ)
    (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (J Λ : ℝ), 0 < r → s + r ≤ K → 0 < k → l' ≤ D → D ≤ W → 2 * k * (K * (D - l') + 4 * (K + 1) ^ 2) ≤
      l' → 𝓛.ArtinGaloisNs1958 x V A →
  𝓛.PolynomialRingsNs74 x A ν Λ → (8 * (K + 1) * (W + 1) ^ 2 : ℕ) * (1 + Λ) ≤ J → ∑ l,
      Height.logHeight₁ (x l) ≤ K * J →
  IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / k) → let z := matrixDef_466 ε x V A ν
  ∃ (u : Bool × Bool → ℚˣ) (inf_place_fld_8 : InfinitePlace ℚ → ComplexAnalyticNs64 σ s 𝓛.s r)
    (κ₁ : FinitePlace ℚ → ComplexAnalyticNs64 σ s 𝓛.s r), (∀ b, AbcStatement.ht (u b : ℚ) ≤ (4 * K + 1) * J) ∧
        (∀ κ ∈ Set.range inf_place_fld_8 ∪ Set.range κ₁, κ.Regular2 z W) ∧
    (∀ (w : InfinitePlace ℚ) i, w (coreArithmeticDef_68 u (inf_place_fld_8 w).real ((inf_place_fld_8 w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    (∀ (w : FinitePlace ℚ) i, w (coreArithmeticDef_68 u (κ₁ w).real ((κ₁ w).wittSubspaceDef_20 z i)) ≤ 1) ∧
    J ≤ ExplicitBounds.infPlaceFinPlaceDef_2 (fun κ : ComplexAnalyticNs64 σ s 𝓛.s r => coreArithmeticDef_68 u κ.real (κ.wittSubspaceDef_534 z D W l')) inf_place_fld_8 κ₁

structure WittSubspaceNs1054 (σ : Type) (s s' r r' : ℕ) (Φ ψ : Type) where
  ε : Fin s ≃ σ
  name : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' (Option Φ)
  span : σ → Fin s' ⊕ Fin r'
  artin_galois_eq_lem_7100 : ψ → ComplexAnalyticNs64 σ s s' r
  classes : WittSubspaceAtPrimeNs Φ (Bool × Bool) ψ (ArtinGaloisNs64 (σ ⊕ Fin r) r' r)

def PolynomialRingsRepresentsNs {Φ S : Type} [CommRing S] (v : Φ → S) (b : Bool) (μ : Option (Φ × (Bool × Bool → ℤ)))
    (y : S × S × ℤ × ℤ) :
    Prop := μ.elim (y.1 = 0) fun μ =>
  y.2.1 * v μ.1 = y.1 ∧ μ.2 = Pi.single (false, b) y.2.2.1 + Pi.single (true, b) y.2.2.2

def WittSubspaceNs1054.ArtinGaloisNs1154 {σ Φ ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r r' : ℕ} (𝓛 : PolynomialRingsNs116 σ r)
    (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (δ D W l' : ℕ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
    (v : Φ → S) : Prop :=
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      mvpolyPolyDef_56 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  ((∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, mvpolyPolyDef_56 c z.x (𝓛.ρ i) = 0 ∧ (MatrixLinearNs1236.PolynomialRingsNs14.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (matrixDetDerivDef fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, mvpolyPolyDef_56 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mvpolyPolyDef_56 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det) ∧
  ((∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
        mvpolyPolyDef_56 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) =
            0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det) ∧
  ∀ f, (𝒩.artin_galois_eq_lem_7100 f).Regular2 z W ∧ PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (some (𝒩.classes.β f))
    ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_534 z D W l') ∧ ∀ i, PolynomialRingsRepresentsNs v (𝒩.artin_galois_eq_lem_7100 f).real (𝒩.classes.z f i)
        ((𝒩.artin_galois_eq_lem_7100 f).wittSubspaceDef_20 z i)

def IsMvpolyPolyIdealEqPred28 : Prop := ∀ (σ γ Φ ψ : Type) [Fintype σ] [DecidableEq σ] (s r r' K δ l y l' : ℕ)
    (𝓛 : PolynomialRingsNs116 σ r)
  (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ 𝓛.s Φ Unit) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (j : 𝓛.γ → γ)
  (I : Ideal (MvPolynomial γ ℤ)),
  let D := l + 10 * K + 10
  let W := K * 2 ^ l * D
  0 < r → s + r ≤ K → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → l' + (r - 1) * (D + 1) =
      r * (l - y - 4) →
  (∀ (S : Type) [CommRing S] (c : γ → S) T Θ (v : Φ → S), IsMvpolyPolyPropPred66 I c →
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c T Θ v →
    𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c ∘ j) T v) →
  ∀ (p : ℕ) [Fact p.Prime], W < p → ∀ c, IsMvpolyPolyPropPred66 I c →
      WittInjStruct 𝓜 𝒩.classes p (2 ^ l + 1) c (20 * K * W)

def MatrixTotDegStruct (a : ℕ) (G : ℕ → ℕ) : Prop :=
  ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' δ g D W l' : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (Λ : ℝ),
  0 < 𝓛.s → s + r ≤ a → r' ≤ s → l' ≤ D → D ≤ W → W ≤ a ^ 3 → 𝓛.PolynomialRingsNs10 g → card γ' ≤ g →
      (∀ k, AbcStatement.ht (c' k) ≤ Λ) →
  (∀ i, (MatrixLinearNs1236.PolynomialRingsNs14.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → 𝓛.ArtinGaloisNs1958 x V A → 𝓛.PolynomialRingsNs74 x A
      ν Λ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  (IsMvpolyPolyInfPlaceExistsPred10 (G g) (G g * (𝓛.height_2 + Λ)) fun i => x (.inl (𝓛.e i))) ∨
  ∃ (γ Φ ψ : Type) (_ : Fintype γ) (_ : Fintype Φ) (_ : Fintype ψ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ 𝓛.s Φ
      Unit)
      (I : Ideal (MvPolynomial γ ℤ))
    (c : γ → ℚ) (j : 𝓛.γ → γ) (𝒩 : WittSubspaceNs1054 σ s 𝓛.s r r' Φ ψ) (ϑ : ℚ) (v : Φ → ℚ), CoreArithmeticModelNs (G g) 𝓜 I ∧
        𝒩.classes.PolynomialRingsNs10 (G g) ∧
    IsMvpolyPolyPropPred66 I c ∧ (∀ k, AbcStatement.ht (c k) ≤ G g * (𝓛.height_2 + Λ)) ∧
    (∀ (S : Type) [CommRing S] (c'' : γ → S) T Θ (v' : Φ → S), IsMvpolyPolyPropPred66 I c'' →
      WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c'' T Θ v' → 𝒩.ArtinGaloisNs1154 𝓛 δ D W l' (c'' ∘ j) T v') ∧
    WittSubspaceWeightsNs12.IsWittSubspacePropPred14 𝓜 c (fun i => x (.inl (𝓛.e i))) ϑ v ∧
        (∀ f, AbcStatement.ht (v f) ≤ G g * (𝓛.height_2 + Λ + ∑ l, AbcStatement.ht (x l))) ∧
    (𝒩.name.map fun o => o.elim 0 v) = matrixDef_466 ε x V A ν ∧
    ∀ κ : ComplexAnalyticNs64 σ s 𝓛.s r, κ.Regular2 (matrixDef_466 ε x V A ν) W → κ ∈ Set.range 𝒩.artin_galois_eq_lem_7100

def IsWittSubspaceLePred66 : Prop := ∀ (s e m : ℕ) (J : ℝ) (t : Fin s → ℚ), 0 ≤ J →
  IsMvpolyPolyInfPlaceExistsPred10 e (J / ((m * (e + 1) ^ s : ℕ) + 1)) t → WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 e m J t

def IsWittSubspaceEqPred436 : Prop := MatrixStruct32 → MatrixSumStruct2 → WittSubspaceNs546
def IsWittSubspaceEqPred240 : Prop :=
  WittSubspaceNs626.IsWittPrimeMonoMemPred2 → MatrixSumStruct2 → IsWittMvpolyPolyExistsPred44 → WittSubspaceWeightNs4 → WittSubspaceHelpersNs →
      IsMvpolyPolyIdealEqPred28
def IsWittSubspaceEqPred100 : Prop := CombinatoricsGraphNs518 → IsCoreArithmeticLePred296 → ∀ a G G', PolynomialRingsNs1930.WittSubspaceNs138.CoreArithmeticNs24 a G G' →
    IsMvpolyPolySumNeZeroPred8 a G → MatrixTotDegStruct a G'
def IsWittSubspaceEqPred904 : Prop := IsCoreArithmeticLePred296 → WittSubspaceNs546 → IsMvpolyPolyIdealEqPred28 → ∀ a G G',
  PolynomialRingsNs1930.WittSubspaceNs138.CoreArithmeticNs24 a G G' → MatrixTotDegStruct a G → IsInfPlaceFinPlaceFinrankLePred12 a G → TotDegSumStruct a G'
def AbelianHeightsAlgebraNs : Prop := IsCoreArithmeticLePred296 → IsWittSubspaceLePred66 → (∀ a, TotDegSumStruct a (coreArithmeticDef_1626 a)^[9 ^ 8]) → SumStruct158

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
