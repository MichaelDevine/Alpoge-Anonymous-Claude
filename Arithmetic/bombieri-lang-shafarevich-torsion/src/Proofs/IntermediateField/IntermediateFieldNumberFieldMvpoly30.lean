import Proofs.General.AuxLemmas343
import Proofs.NumberField.NumberFieldMvpolyFinrankDefs2
import Proofs.NumberField.NumberFieldMvpolyMatrix64
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3482
open MvPolynomial Module Matrix AuxNs aux_sym_10004 aux_sym_10004.L aux_sym_10004.C AuxNs6818.AuxNs4035
open AuxNs6818 (AuxNs2056)
noncomputable section

def numberFieldFinrankDef_23 : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : aux_sym_10004.aux_sym_328 K N s) (X Y : Set (auxDef_270 K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → ¬ AuxStruct27 (c * s ^ c) X
def intermediateFieldNumberFieldFinrankDef_51 (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, aux_sym_10004.aux_sym_328 K N (e j)) (X : ℕ → Set (auxDef_270 K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).AuxNs8 (X j) (X (j + 1))) → (∀ j ≤ L, AuxNs1402 U (X j)) →
  ∃ aux_sym_4578 : (K →+* aux_sym_7787) → (K →+* aux_sym_7787) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', aux_sym_4578 σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      numberFieldLogDef_14 K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', aux_sym_4578 σ σ' → ∃ γ : Fin (N + 1) → AuxNs223 aux_sym_7787 N, auxDef_6619 (W ^ k) γ ∧
      aux_sym_10349 (W ^ k) (X 0) fun x => ∃ a : aux_sym_7787, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def numberFieldFinrankRingHomDef_19 : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.aux_sym_328 K N δ) (σ : K →+* aux_sym_7787)
  (g : aux_sym_5412 N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → AuxNs21 g → c * finrank ℚ K * ε ≤ 1 →
    ¬ AuxStruct27 (c * finrank ℚ K ^ c) (AuxNs2056 f ε)
def numberFieldMatrixFinrankDef_12 (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ aux_sym_8248 (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : aux_sym_10004.aux_sym_328 K N s)
  (X Y : Set (auxDef_270 K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + numberFieldLogDef_14 K) ≤ U → Φ.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y →
    ∃ u : GL (Fin (N + 1)) K, aux_sym_10349 b X fun x => ht (u.1.mulVec x) ≤ η * U
def numberFieldFinrankDef_89 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ aux_sym_8248 (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.aux_sym_328 K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ AuxStruct27 (c * finrank ℚ K ^ κ) (AuxNs2056 f ε)
def numberFieldMatrixFinrankDef_20 : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : AuxNs423 K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def numberFieldFinsetCardDef_11 : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ AuxStruct27 D {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x} → (∀ P ∈ S, f.AuxStruct325 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : AuxNs423 K q n T, ∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)
def numberFieldDef_81 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (D : ℕ) (x : auxDef_270 K 2),
  x ≠ 0 → ¬ f.AuxStruct28 x → ¬ AuxStruct27 D {y | ∃ j ≤ c * D ^ c, y = f.aux_sym_47^[j] x} → Nonempty (AuxNs4840 f δ0 D (c * D ^ c) x)
def numberFieldFinrankDef_39 : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (aux_sym_8270 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, aux_sym_10004.aux_sym_328 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, aux_sym_8270^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (aux_sym_8270 s) = δ * m s) →
  (∀ s, AuxStruct27 (c * finrank ℚ K ^ κ) (auxDef_5618 (aux_sym_4865 aux_sym_8270 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def auxDef_6351 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (D a : ℕ)
  (x : auxDef_270 K 2) (ε : ℝ) (Z : AuxNs4840 f δ0 D a x), ¬ f.AuxStruct28 x → x ∈ AuxNs2056 f.aux_decl_92 ε → (∀ s, ¬ aux_sym_1491 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def numberFieldFinrankDef_99 : Prop := ∃ c ≤ aux_sym_8248 (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (P : aux_sym_3628 (aux_sym_7932 K) 2)
  (O : aux_sym_9762 (aux_sym_7932 K) P.Φ) (z : P.Φ) (x : auxDef_270 K 2) (ε : ℝ), Over (aux_sym_2528 f δ0) P P → aux_sym_7622 P → aux_sym_1491 P → aux_sym_34 P O → AuxNs165 P O z →
    O.AuxNs4442 P.y (up x) → ¬ f.AuxStruct28 x → x ∈ AuxNs2056 f.aux_decl_92 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def numberFieldFinrankRingHomDef_13 : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (σ : K →+* aux_sym_7787)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ AuxStruct27 D {x : auxDef_270 K 2 | x ≠ 0 ∧ f.AuxStruct28 x} → (∀ P ∈ S, f.AuxStruct28 P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : AuxNs423 K (δ ^ 2) n T, ∀ ν ≤ T, AuxNs1402 H₀ (C.Y ν)) ∨ Nonempty (MvpolyRingHomEvalStruct f σ b D n J)
def numberFieldFinrankRingHomDef_18 : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* aux_sym_7787) (m : ℕ) (C : aux_sym_5591 σ m) (X : Set (auxDef_270 K 1))
  (g : GL (Fin 3) aux_sym_7787) (U : ℝ), 1 ≤ U → AuxStruct27 (c * m ^ c) X → (∀ t ∈ X, aux_sym_10583.aux_decl_372 (g.1 *ᵥ C.aux_sym_283 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def auxDef_12066 : Prop := numberFieldFinrankDef_23 → (∀ N, intermediateFieldNumberFieldFinrankDef_51 N) → numberFieldFinrankRingHomDef_19 → (∀ N, 1 ≤ N → numberFieldMatrixFinrankDef_12 N) → numberFieldFinrankDef_89
def auxDef_619 : Prop := numberFieldFinrankDef_89 → numberFieldFinrankDef_13 ∧ numberFieldMvpolyFinrankDef_68
def auxDef_4778 : Prop := numberFieldFinrankDef_23 → intermediateFieldNumberFieldFinrankDef_51 1 → numberFieldMatrixFinrankDef_20
def auxDef_3639 : Prop := numberFieldFinrankDef_89 → numberFieldMatrixFinrankDef_20 → numberFieldFinrankDef_25
def auxDef_5682 : Prop := numberFieldFinrankDef_89 → numberFieldFinsetCardDef_11 → numberFieldMatrixFinrankDef_20 → numberFieldFinrankFinsetDef
def auxDef_5121 : Prop := numberFieldFinrankDef_89 → numberFieldFinrankRingHomDef_13 → numberFieldMatrixFinrankDef_20 → auxDef_122

end
end AuxNs3482
