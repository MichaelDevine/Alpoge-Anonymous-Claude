module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664
open NumberField Module AbcStatement Filter Matrix

structure MatrixLinearNs2800 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] MatrixLinearNs2800.field MatrixLinearNs2800.charZero

def MatrixLinearNs2800.ArtinGaloisNs60 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : MatrixLinearNs2800 U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def padicNormAbsPrimeDef (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure MatrixLinearNs708 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : MatrixLinearNs2800 U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure MatrixLinearNs598 (𝒮 : MatrixLinearNs708) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.ArtinGaloisNs60 (ι x)
  combinatorics_graph_eq_lem_462 : ∀ y, 𝒮.𝔸.ArtinGaloisNs60 y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] MatrixLinearNs598.field MatrixLinearNs598.charZero

namespace MatrixLinearNs598
variable {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮)

def CombinatoricsGraphNs372 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def MatrixLinearNs2364 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι f)) = 1

def primeDef_174 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def IsMatrixDetPrimeMemPred {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.MatrixLinearNs2364 i w (f k)},
    padicNormAbsPrimeDef w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def convex_measure_eq_lem_7024 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.IsMatrixDetPrimeMemPred Φ m i w)) / 𝒮.J i) 𝒮.U

def CoreArithmeticNs1004 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.MatrixLinearNs2364 i w f →
    padicNormAbsPrimeDef w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def IsMatrixDetExistsPred60 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.CoreArithmeticNs1004 Φ (fun f => e *ᵥ X.primeDef_174 v f) a μ

def MatrixLinearNs220 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def IsSubmoduleMemPred18 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.MatrixLinearNs220 v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def matrixLinearDef_792 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 X.D) - X.convex_measure_eq_lem_7024 Φ (X.primeDef_174 v)

def IsMatrixLinearExistsPred284 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end MatrixLinearNs598

def IsTendstoEqPred8 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (MatrixLinearNs2800 U J F)

def IsAbsExistsPred228 : Prop := ∀ 𝒮 : MatrixLinearNs708, (∀ y : Finset 𝒮.𝔸.L, ∃ X : MatrixLinearNs598 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.ArtinGaloisNs60 x} ∪ y)) ∧ ∀ X : MatrixLinearNs598 𝒮, X.IsSubmoduleMemPred18 X.D

open Classical in
def IsLogPrimeSumEventuallyPred : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def IsMatrixLinearLePred66 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CombinatoricsGraphNs372 Φ → X.CombinatoricsGraphNs372 Φ' → Φ ⊆ Φ' → X.MatrixLinearNs220 v → X.matrixLinearDef_792 Φ v ≤ X.matrixLinearDef_792 Φ' v

def IsMatrixLinearLtPred18 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.CombinatoricsGraphNs372 Φ → X.IsSubmoduleMemPred18 v →
    (∀ Φ', X.CombinatoricsGraphNs372 Φ' → Φ ⊆ Φ' → X.IsMatrixDetExistsPred60 Φ' v (-lam)) → X.IsMatrixLinearExistsPred284 v

def ArtinGaloisNs1686 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CombinatoricsGraphNs372 Φ → X.MatrixLinearNs220 v → X.IsMatrixLinearExistsPred284 v → X.matrixLinearDef_792 Φ v ≤ 𝒮.η

def IsMatrixLinearEqPred282 : Prop := ∀ (𝒮 : MatrixLinearNs708) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K), X.CombinatoricsGraphNs372 Φ →
  ∀ ε > (0 : ℝ), X.IsMatrixDetExistsPred60 Φ X.D (𝒮.η + ε)

def IsMatrixLinearEqPred1928 : Prop := AbelianHeightsStruct214 → PolynomialRingsNs52 {1} → IsLogPrimeSumEventuallyPred

end Arithmetic2.V.MatrixLinearNs1664
