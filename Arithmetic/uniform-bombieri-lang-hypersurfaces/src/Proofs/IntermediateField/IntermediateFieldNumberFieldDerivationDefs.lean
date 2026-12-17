module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479
open NumberField Module aux_sym_4157 Filter Matrix

structure AuxNs6563 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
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

attribute [instance] AuxNs6563.field AuxNs6563.charZero

def AuxNs6563.AuxNs296 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : AuxNs6563 U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def aux_sym_5179 (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure AuxNs1802 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : AuxNs6563 U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure AuxNs1544 (𝒮 : AuxNs1802) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.AuxNs296 (ι x)
  aux_sym_1139 : ∀ y, 𝒮.𝔸.AuxNs296 y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] AuxNs1544.field AuxNs1544.charZero

namespace AuxNs1544
variable {𝒮 : AuxNs1802} (X : AuxNs1544 𝒮)

def AuxNs2493 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def aux_sym_9047 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → aux_sym_5179 w (𝒮.𝔸.val i (X.ι f)) = 1

def aux_sym_7139 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def finsetOptionDef_6 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.aux_sym_9047 i w (f k)},
    aux_sym_5179 w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def aux_sym_10069 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.finsetOptionDef_6 Φ m i w)) / 𝒮.J i) 𝒮.U

def AuxNs1833 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.aux_sym_9047 i w f →
    aux_sym_5179 w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def derivationMatrixDetDef_15 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.AuxNs1833 Φ (fun f => e *ᵥ X.aux_sym_7139 v f) a μ

def AuxNs670 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def derivationSubmoduleDef_10 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.AuxNs670 v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def aux_sym_5624 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.aux_sym_10069 Φ (X.aux_sym_7139 X.D) - X.aux_sym_10069 Φ (X.aux_sym_7139 v)

def derivationDef_68 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end AuxNs1544

def numberFieldTendstoFilterDef : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (AuxNs6563 U J F)

def auxDef_8798 : Prop := ∀ 𝒮 : AuxNs1802, (∀ y : Finset 𝒮.𝔸.L, ∃ X : AuxNs1544 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.AuxNs296 x} ∪ y)) ∧ ∀ X : AuxNs1544 𝒮, X.derivationSubmoduleDef_10 X.D

open Classical in
def eventuallyLogOptionDef : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (aux_sym_5179 w (𝒮.𝔸.val i (X.ι (aux_sym_7846 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, aux_sym_5179 w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def derivationFinsetDef_5 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs2493 Φ → X.AuxNs2493 Φ' → Φ ⊆ Φ' → X.AuxNs670 v → X.aux_sym_5624 Φ v ≤ X.aux_sym_5624 Φ' v

def auxDef_3850 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.AuxNs2493 Φ → X.derivationSubmoduleDef_10 v →
    (∀ Φ', X.AuxNs2493 Φ' → Φ ⊆ Φ' → X.derivationMatrixDetDef_15 Φ' v (-lam)) → X.derivationDef_68 v

def AuxNs3730 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.AuxNs2493 Φ → X.AuxNs670 v → X.derivationDef_68 v → X.aux_sym_5624 Φ v ≤ 𝒮.η

def finsetDef_74 : Prop := ∀ (𝒮 : AuxNs1802) (X : AuxNs1544 𝒮) (Φ : Finset X.K), X.AuxNs2493 Φ →
  ∀ ε > (0 : ℝ), X.derivationMatrixDetDef_15 Φ X.D (𝒮.η + ε)

def auxDef_13611 : Prop := auxDef_12438 → AuxNs207 {1} → eventuallyLogOptionDef

end aux_sym_5167.V.aux_sym_6479
