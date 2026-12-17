import Proofs.NumberField.NumberFieldFinrank
import Proofs.NumberField.NumberFieldMvpolyMatrixLe16
import Proofs.NumberField.NumberFieldMvpolyRingHomEq4
set_option autoImplicit false

namespace AuxNs6818.AuxNs4035
open MvPolynomial Module AuxNs aux_sym_10004 aux_sym_10004.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure AuxNs4840 (f : aux_sym_10004.AuxNs1847 K δ) (δ0 : 0 < δ) (D a : ℕ) (x : auxDef_270 K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → aux_sym_3628 (aux_sym_7932 K) 2
  aux_sym_8270 : σ → σ
  o : ∀ s, Over (aux_sym_2528 f δ0) (C s) (C (aux_sym_8270 s))
  aux_sym_5201 : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, aux_sym_8270^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, aux_sym_8270^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  aux_sym_3724 : ∀ s, aux_sym_7622 (C s)
  co : ∀ s, ∃ O z, aux_sym_34 (C s) O ∧ AuxNs165 (C s) O z ∧ ∃ j ≤ a, O.AuxNs4442 (C s).y (up (f.aux_sym_47^[j] x))
def auxDef_13518 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (D : ℕ) (x : auxDef_270 K 2),
  x ≠ 0 → ¬ f.AuxStruct28 x → ¬ AuxStruct27 D {y | ∃ j ≤ c * D ^ c, y = f.aux_sym_47^[j] x} → Nonempty (AuxNs4840 f δ0 D (c * D ^ c) x)
def aux_sym_4865 {σ : Type} (aux_sym_8270 : σ → σ) {e : σ → ℕ} (ψ : ∀ s, aux_sym_10004.aux_sym_328 K 1 (e s)) (z : σ × auxDef_270 K 1) : σ × auxDef_270 K 1 :=
  (aux_sym_8270 z.1, (ψ z.1).aux_sym_47 z.2)
def auxDef_5618 {σ : Type} (T : σ × auxDef_270 K 1 → σ × auxDef_270 K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (auxDef_270 K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def auxDef_13288 : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (aux_sym_8270 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, aux_sym_10004.aux_sym_328 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, aux_sym_8270^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (aux_sym_8270 s) = δ * m s) →
  (∀ s, AuxStruct27 (c * finrank ℚ K ^ c) (auxDef_5618 (aux_sym_4865 aux_sym_8270 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def auxDef_13475 : Prop := numberFieldMatrixFinrankDef_3 → auxDef_13288
def auxDef_4220 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (D a : ℕ)
  (x : auxDef_270 K 2) (ε : ℝ) (Z : AuxNs4840 f δ0 D a x), ¬ f.AuxStruct28 x → x ∈ AuxNs2056 f.aux_decl_92 ε → (∀ s, ¬ aux_sym_1491 (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def auxDef_3149 : Prop := auxDef_13288 → auxDef_4220
def auxDef_7869 : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : aux_sym_10004.AuxNs1847 K δ) (P : aux_sym_3628 (aux_sym_7932 K) 2)
  (O : aux_sym_9762 (aux_sym_7932 K) P.Φ) (z : P.Φ) (x : auxDef_270 K 2) (ε : ℝ), Over (aux_sym_2528 f δ0) P P → aux_sym_7622 P → aux_sym_1491 P → aux_sym_34 P O → AuxNs165 P O z →
    O.AuxNs4442 P.y (up x) → ¬ f.AuxStruct28 x → x ∈ AuxNs2056 f.aux_decl_92 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def aux_sym_2880 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : aux_sym_3628 (aux_sym_7932 K) 2) (O : aux_sym_9762 (aux_sym_7932 K) P.Φ) (z : P.Φ), aux_sym_8954 O z →
  O.aux_sym_61 z = -2 → ∃ (T : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : auxDef_270 K 2) (c : K), v.AuxNs4442 P.y (up p) →
    Val P z v c → ht (![c, 1] : auxDef_270 K 1) ≤ (2 * P.e + 4) * ht p + C
def aux_sym_7776 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : auxDef_270 K 1) ≤ 40 * (ht (![a, 1] : auxDef_270 K 1) + ht (![b, 1] : auxDef_270 K 1)) + C
def auxDef_5631 : Prop := auxDef_6280 → aux_sym_2880 → aux_sym_7776 → auxDef_7869
def auxDef_2876 : Prop := auxDef_6280 → auxDef_13518 → auxDef_4220 → auxDef_7869 → numberFieldFinrankDef_25

end
end AuxNs6818.AuxNs4035
