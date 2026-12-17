module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.NumberField.NumberFieldPlaceMvpoly14

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Height MvPolynomial Module Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.aux_sym_6479.aux_sym_340
open aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.AuxNs1934.AuxNs47
open Fintype (card)
variable (G : ℕ → ℕ)

def numberFieldFinrankCoeffDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def AuxNs5811 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.AuxNs32 g → (∀ l, aux_sym_388 g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : AuxStruct14 X.K K₁ X.s) (x' : μ → K₁)
      (z : AuxStruct13 K₁ F), aux_decl_277 X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, aux_sym_9536 (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, aux_sym_6190 (G e) (X.z.val ∘ X.y) ∨ auxDef_12161 e (algebraMap X.K K₁ ∘ X.y) z

def AuxNs1808 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : AuxStruct14 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.AuxNs32 g → aux_decl_277 X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, aux_sym_7846 aux_sym_1508 (u β) ≠ 0 ∧ aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (aux_sym_7846 aux_sym_1508 (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, aux_sym_9536 (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K₁ F), auxDef_12161 (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          aux_sym_5267 (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def AuxNs5821 : Prop := ∀ (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.aux_decl_607 G g J →
  AuxNs1384 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    auxDef_7966 E (aux_sym_127 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def AuxNs3050 : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → auxDef_7966 E Λ f m →
    (∀ β k, AuxNs562 N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, aux_sym_5267 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def AuxNs6786 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : AuxStruct14 X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.aux_decl_607 G g J →
  aux_decl_277 X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, aux_sym_7846 aux_sym_1508 (u β) ≠ 0 ∧ aux_sym_9536 g (algebraMap X.K K₁ ∘ X.y) (ι (aux_sym_7846 aux_sym_1508 (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 K₁ F), auxDef_12161 (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def numberFieldPlaceMvpolyDef_2 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, aux_sym_388 g (ρ i)) → (∀ k, aux_sym_388 g (p k) ∧ aux_sym_388 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      AuxNs332 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      aux_sym_6190 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_2 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_2 u v' (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def numberFieldFinrankLogDef_39 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), auxDef_4018 g P T → auxDef_5423 P T → card B ≤ g → (∀ β i, AuxNs6360 g P.x (u β i)) →
  (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (aux_sym_6190 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def AuxNs6863 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_5423 P T → auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, AuxNs3351 P.x y →
      aux_sym_6190 (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.logSumDef_13 y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def AuxNs1273 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → intermediateFieldMvpolyAlgHomDef → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  polyCardCoeffDef G → AuxNs5811 G'
def AuxNs3406 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs296.numberFieldFinrankSumDef_6 → ∀ G G', Lift G G' →
  AuxNs32.AuxNs263 G → numberFieldSumDef_3 G → intermediateFieldDerivationRingHomDef_4 G → AuxNs1808 G'
def auxDef_9373 : Prop := auxDef_9063 → AuxNs5957.intermediateFieldDerivationDef_13 → aux_sym_6479.aux_sym_66.AuxNs1230 → aux_sym_66.finsetDef_199 →
  ∀ G G₁ H G', aux_decl_571 G G₁ H G' → AuxNs32.AuxNs263 G → AuxNs1781 G → (finsetDef_74 G fun _ => True) → auxDef_78 G₁ H →
    AuxNs5821 G'
def auxDef_9692 : Prop := AuxNs5228 → AuxNs4491 → ∀ G G', Lift G G' → AuxNs3050 G'
def AuxNs1088 : Prop := auxDef_9063 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G → AuxNs1808 G →
  numberFieldAlgHomFinsetDef_3 G → AuxNs5821 G → AuxNs3050 G → AuxNs6786 G'
def auxDef_3327 : Prop := auxDef_9063 → AuxNs1299 → numberFieldFinrankCoeffDef → auxDef_1953 → ∀ G G₁ H G', aux_decl_571 G G₁ H G' →
  AuxNs32.AuxNs263 G → mvpolyCardDef_13 G → AuxNs5811 G → AuxNs6786 G → auxDef_78 G₁ H → AuxNs6852 G'
def auxDef_9418 : Prop := AuxNs296.numberFieldSumDef_6 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → mvpolyCardDef_13 G → AuxNs6852 G →
  numberFieldPlaceMvpolyDef_14 G' G'
def auxDef_5562 : Prop := ∀ G G', Lift G G' → numberFieldSumDef_3 G → numberFieldPlaceMvpolyDef_14 G G → numberFieldPlaceMvpolyDef_2 G'
def auxDef_7146 : Prop := ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_2 G → numberFieldPlaceFinrankDef_95 G' G'
def auxDef_11106 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinsetSumDef_3 G → numberFieldPlaceMvpolyDef_14 G G →
  numberFieldFinrankLogDef_39 G'
def auxDef_2536 : Prop := AuxNs6103.AuxNs5265 → AuxNs6103.numberFieldFinrankAevalDef_3 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  aevalDef_24 G → AuxNs4517 G → numberFieldFinrankLogDef_39 G → AuxNs6863 G'
def auxDef_11652 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ G, AuxNs6863 G → auxDef_9033 G G

end aux_sym_5167.V.AuxNs1934.aux_sym_340
