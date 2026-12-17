module
public import Proofs.NumberField.NumberFieldPlaceDerivation3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340
open Fintype (card)
variable (G : ℕ → ℕ)

def auxDef_3752 : Prop := ∀ (E : AuxNs1828) (g : ℕ), card E.τ ≤ g →
  {f | aux_sym_9536 g E.y f}.Finite ∧ {f | aux_sym_9536 g E.y f}.ncard ≤ G g

def polyCardCoeffDef : Prop := ∀ (E : AuxNs1828) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, aux_sym_9536 g E.y (P.coeff k)) → P.eval x = 0 → aux_sym_9536 (G g) E.y x

def AuxNs5400 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.AuxStruct302 g c →
  aux_sym_9536 g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, aux_sym_9536 (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def derivationDef_5 (E : AuxNs1828) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, aux_sym_9536 g E.y f → auxDef_5298 O strict D f

def auxDef_4300 : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.AuxStruct302 g c → ∀ strict D, derivationDef_5 E O strict D (gen c) (G g) →
    derivationDef_5 E O strict D {x | IsAlgebraic (gen c) x} g

def finsetOptionProdDef : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.AuxStruct302 g c → f ∈ gen c → f ≠ 0 → aux_sym_9536 g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ AuxNs1384 (G g) E.y R ∧
      aux_sym_9536 (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def AuxNs2777 : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.AuxStruct302 g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    derivationDef_5 E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ derivationDef_5 E O strict D' (gen c) g

def derivationDef_131 : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.AuxStruct302 g c → ∀ strict D, derivationDef_5 E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ derivationDef_5 E O strict D' Set.univ g

def algHomDef_74 : Prop := ∀ (E : AuxNs1828) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.AuxStruct302 g a → E.AuxStruct302 g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 E.K F) (w : AbsoluteValue F ℝ), auxDef_12161 (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ aux_decl_754 w (G g) * w (z.val (b k))

def AuxNs1101 : Prop := ∀ (X : AuxStruct121) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.AuxNs1374 g (G g) J → intermediateFieldDerivationDef_17 X.κ D ξ → X.AuxNs670 g D → (∀ i, aux_sym_9536 g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, aux_sym_9536 g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ intermediateFieldDef_48 X.κ t ∧ aux_sym_9536 (G g) X.y (τ k)) ∧ 1 ≤ G g * aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B) τ)) ∧
      ((∀ i, aux_sym_5179 w (X.z.val (ξ i)) = 1) →
        1 < aux_sym_5179 w (X.z.val (aux_sym_7846 (D ∘ B) τ)) ∨ ∀ k, aux_sym_5179 w (X.z.val (τ k)) = 1)

def aux_decl_277 (X : AuxStruct121) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : AuxStruct14 X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def numberFieldAlgHomFinsetDef_3 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : AuxStruct14 X.K K₁ X.s), X.AuxNs32 g → aux_decl_277 X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ AuxNs1384 (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K₁ F),
      auxDef_12161 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) x →
      AuxNs562 N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def auxDef_9248 : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def auxDef_8525 : Prop := ∀ G G', Lift G G' → auxDef_3752 G'
def AuxNs1070 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → polyCardCoeffDef G'
def auxDef_3722 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs5400 G'
def auxDef_5590 : Prop := AuxNs1551 → coeffMultisetProdDef → multisetEvalProdDef → ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G →
  polyCardCoeffDef G → AuxNs5400 G → auxDef_4300 G'
def auxDef_5708 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → polyCardCoeffDef G → finsetOptionProdDef G'
def auxDef_12914 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → polyCardCoeffDef G →
  finsetOptionProdDef G → AuxNs2777 G'
def auxDef_4354 : Prop := ∀ G G', AuxNs156 1 G G' → auxDef_4300 G → AuxNs2777 G → derivationDef_131 G'
def auxDef_1547 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → finsetDef_420 G → algHomDef_74 G'
def auxDef_13082 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → derivationAlgHomDef_37 → auxDef_9248 →
  ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → derivationDef_131 G → algHomDef_74 G → AuxNs1101 G'
def auxDef_10249 : Prop := AuxNs5957.intermediateFieldDerivationDef_13 → derivationAlgHomDef_37 → auxDef_9248 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  auxDef_3752 G → auxDef_4300 G → algHomDef_74 G → numberFieldAlgHomFinsetDef_3 G'

end aux_sym_5167.V.AuxNs1934.AuxNs228
