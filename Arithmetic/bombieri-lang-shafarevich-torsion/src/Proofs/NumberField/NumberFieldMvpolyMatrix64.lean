import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation5
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank7
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004
open MvPolynomial Module AuxNs Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def AuxNs1847.up (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (y : auxDef_270 aux_sym_7787 2) : auxDef_270 aux_sym_7787 2 := fun i => eval₂ σ y (f.F i)
def AuxNs5436 (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (b : ℕ) (x : auxDef_270 aux_sym_7787 2) : Prop :=
  ¬ AuxStruct27 b {y : auxDef_270 aux_sym_7787 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : aux_sym_7787), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (g : GL (Fin 3) aux_sym_7787) (U : ℝ) : Prop := ∀ y : auxDef_270 aux_sym_7787 2,
  (∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → aux_sym_10583.aux_decl_372 (g.1 *ᵥ y) ≤ U
structure aux_sym_5591 (σ : K →+* aux_sym_7787) (m : ℕ) where
  ι : Fin 3 → AuxNs223 K 1
  q : AuxNs223 K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  aux_sym_5360 : ∀ t : auxDef_270 aux_sym_7787 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def aux_sym_5591.aux_sym_283 {σ : K →+* aux_sym_7787} {m : ℕ} (C : aux_sym_5591 σ m) (t : auxDef_270 aux_sym_7787 1) : auxDef_270 aux_sym_7787 2 := fun i => eval₂ σ t (C.ι i)
structure MvpolyRingHomEvalStruct (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, aux_sym_5591 σ (m j)
  φ : ∀ j, aux_sym_328 K 1 (e j)
  X : ℕ → Set (auxDef_270 K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).AuxNs8 (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, AuxStruct27 n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.AuxStruct28 fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → AuxNs5436 f σ b ((C j).aux_sym_283 t) → AuxNs5436 f σ b ((C j).aux_sym_283 t') → ∃ c : aux_sym_7787, t' = c • t

def numberFieldFinrankRingHomDef_3 : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ AuxStruct27 D {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x} → (∀ P ∈ S, f.AuxStruct28 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : AuxNs423 K q n T, ∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)) ∨ Nonempty (MvpolyRingHomEvalStruct f σ b D n J)
def auxDef_11303 : Prop := AuxNs4446.numberFieldFinrankFinsetDef_28 → numberFieldFinrankRingHomDef_3
def aux_sym_7303 : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* aux_sym_7787) (m : ℕ) (C : aux_sym_5591 σ m) (X : Set (auxDef_270 K 1))
  (g : GL (Fin 3) aux_sym_7787) (U : ℝ), 1 ≤ U → AuxStruct27 (c * m ^ c) X → (∀ t ∈ X, aux_sym_10583.aux_decl_372 (g.1 *ᵥ C.aux_sym_283 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def auxDef_12887 : Prop := numberFieldDerivationFinrankDef → aux_sym_7303
def numberFieldFinrankRingHomDef_41 : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs1847 K δ) (σ : K →+* aux_sym_7787) (D J : ℕ)
  (C : MvpolyRingHomEvalStruct f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) aux_sym_7787) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, AuxNs1402 τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def auxDef_4925 : Prop := numberFieldDerivationFinrankDef → AuxNs4446.numberFieldFinrankFinsetDef_28 → numberFieldFinrankRingHomDef_41
def auxDef_6283 : Prop := aux_decl_852 → numberFieldFinrankRingHomDef_3 → aux_sym_7303 → numberFieldMatrixFinrankDef_3 → numberFieldFinrankRingHomDef_41 → AuxNs5392

end
end aux_sym_10004
