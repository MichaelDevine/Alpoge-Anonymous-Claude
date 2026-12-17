import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly30
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace27
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)

def mvpolyIdealFinsetDef_8 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ AuxNs3482.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)), 2 ≤ T → AuxNs6552 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι aux_sym_7787)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (z : ι → Ω), Top S z → aux_sym_407 aux_sym_7787 z ∈ Ps) ∧ ∀ a : ι → aux_sym_7787, aux_sym_7508 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def mvpolyCardAevalDef_6 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ AuxNs3482.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AuxNs292 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ aux_sym_7787, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def mvpolyCardAevalDef_10 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ AuxNs3482.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω), 2 ≤ T → AuxNs6552 S T → Top S z → ∃ r : MvPolynomial ι aux_sym_7787, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → aux_sym_7787, aux_sym_7508 S a → eval a r ≠ 0 → aux_sym_407 aux_sym_7787 z ≤ aux_sym_407 aux_sym_7787 a
def mvpolyCardAevalDef_9 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ AuxNs3482.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι aux_sym_7787)) (Ω : Type) [Field Ω]
  [Algebra aux_sym_7787 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι aux_sym_7787), 2 ≤ T → AuxNs6552 S T → Top S z →
  (∀ i, aux_sym_9507 aux_sym_7787 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ aux_sym_7787, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      aux_sym_4240 aux_sym_7787 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def auxDef_13299 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 20 N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → AuxNs292 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def mvpolyEvalDef_4 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 20 N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)), 2 ≤ T → AuxNs6552 S T → ∃ q q' : aux_sym_918 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → aux_sym_7787, aux_sym_7508 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_7787 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AuxNs292 ξ ∧ AuxNs292 η ∧
      aux_sym_7508 S (Sum.elim ξ η) ∧ aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b)
def auxDef_6716 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 20 N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField aux_sym_7787 Ω), 2 ≤ T → AuxNs6552 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (aux_sym_47 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, aux_sym_9507 aux_sym_7787 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin aux_sym_7787 (Set.range (aux_sym_47 Φ η))) → (∃ l, ¬ aux_sym_9507 aux_sym_7787 ξ (aux_sym_47 Φ η l)) → Φ.d ≤ T ^ c
def finrankDef_18 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 20 N, ∀ (T : ℕ) (S : Set (aux_sym_3199 N)) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  AuxNs6552 S T → Top S (Sum.elim ξ η) → AuxNs292 ξ → (∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p a) ∧
      finrank aux_sym_7787 (aux_sym_8115 aux_sym_7787 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def mvpolyAevalSumDef_9 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def mvpolyFinrankAevalDef : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 40 N, ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → aux_sym_7787) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AuxNs292 ξ → AuxNs790 E R ψ B → aeval η B ≠ 0 →
  AuxNs4233 ξ η (Φ.d ^ c) (fun a b => aux_sym_10453 Φ H a ∧ aux_sym_10453 Φ' H b ∧ μ.aux_sym_246 cc ψ a b ≤ β₀) → ∃ q : aux_sym_3199 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      aux_sym_10453 Φ H a → aux_sym_10453 Φ' H b → μ.aux_sym_246 cc ψ a b ≤ β₀ + 1 / R
def mvpolyAevalEvalDef_2 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 40 N, ∀ (S : Set (aux_sym_3199 N)) (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → AuxNs6552 S R → Top S (Sum.elim ξ η) →
  AuxNs292 ξ → (∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)) →
  AuxNs4233 ξ η (Φ.d ^ c) (fun a b => aux_sym_2464 Φ U a ∧ aux_sym_2464 Φ' U b ∧ aux_decl_307 (aux_sym_47 Φ a) ≤ U ∧ ∀ l, aux_decl_69 (aux_sym_47 Φ' b l) ≤ h₀) →
  ∃ q : aux_sym_3199 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → aux_sym_2464 Φ U a → aux_sym_2464 Φ' U b →
      ∀ l, aux_decl_69 (aux_sym_47 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + aux_decl_307 (aux_sym_47 Φ a))
def numberFieldDef_229 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : aux_sym_328 K N e) (X Y : Set (auxDef_270 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → AuxStruct27 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 g a) + e ^ c * U
def numberFieldMvpolyDef_6 : Prop := ∀ N, ∃ c ≤ AuxNs3482.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : aux_sym_328 K N e) (X Y : Set (auxDef_270 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → AuxStruct27 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      AuxNs163 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • aux_sym_41 a ∈ X → ∀ i,
        aux_decl_69 (aux_sym_5955 g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def auxDef_6522 : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ AuxNs3482.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : AuxNs6111 N L W c₀ (W ^ k), ∃ (q q' : aux_sym_918 N) (G : Fin N → aux_sym_918 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end aux_sym_10004.K
