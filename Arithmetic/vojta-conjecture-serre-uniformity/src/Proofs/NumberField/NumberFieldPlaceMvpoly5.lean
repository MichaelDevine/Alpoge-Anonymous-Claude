import Proofs.NumberField.NumberFieldMvpolyPolyDefs
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly58
import Proofs.Derivation.DerivationMvpolyPoly27
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Matrix aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_349
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open aux_sym_4157 (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def AuxNs143 {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def placeMatrixExpDef (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    aux_sym_2211 m ≤ Λ ∧ (∀ w : FinitePlace F, AuxNs143 x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, AuxNs143 x A (Γ * V) fun t => w t ≤ Real.exp Λ

def auxDef_2803 {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def auxDef_218 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, aux_sym_388 (size L) (ρ i)) → AuxNs332 ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    aux_sym_270 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + aux_sym_4185 a 4)
  aux_sym_6190 (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ aux_sym_270 (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ placeMatrixExpDef x V A (2 ^ S * Real.log X)

def cardDef_77 : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → placeMatrixExpDef x V A Λ → auxDef_2803 N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, matrixDetDef_2 x V (a w) ≠ 0) →
    (∀ w, matrixDetDef_2 x V (b w) ≠ 0) → aux_sym_5267 (matrixDetDef_2 x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))

def algHomDef_269 {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.AuxNs315 (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.aux_sym_271 (algebraMap ℚ K ∘ c) t ϑ = ξ

def numberFieldPlaceMvpolyDef_27 {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ z ∧ ∀ I v, 𝒮.aux_sym_14 c t ϑ I ≠ 0 →
  (∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) → w (𝒮.auxDef_7086 c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.aux_sym_14 c t ϑ I') ≤ w (𝒮.aux_sym_14 c t ϑ I)) →
      w (𝒮.auxDef_7086 c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def numberFieldMvpolyFinrankDef_104 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ h_step_41793,
    𝒮.AuxNs26 ρ (algebraMap ℚ E ∘ c) n z q t₀ h_step_41793 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def algHomCardDef_4 (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (h_step_41793 : E), 𝒮.AuxNs315 (algebraMap ℚ E ∘ c) t₀ h_step_41793 ∧
    𝒮.aux_decl_392 (algebraMap ℚ E ∘ c) t₀ h_step_41793 fun b k => (z b k : E)
end

def ringHomComplexNormDef_3 {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def mvpolyAlgHomLogDef : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.aux_sym_8954 X L (y l)) → aux_sym_388 (size L) P →
    𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (aux_sym_636 (algebraMap ℚ 𝒢.K ∘ c) y P)

def logAevalDef : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.AuxNs1374 a X L 2 → 𝒢.AuxNs220 a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.AuxNs32 0 (size (L + 2 * aux_sym_4185 a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * aux_sym_4185 a 2) * Real.log X) ∧
      𝒢.aux_sym_8954 X (L + 3 * aux_sym_4185 a 2) ϑ ∧ algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.AuxNs91 ρ c e

def algHomLogCardDef : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.AuxNs1374 a X L 3 → 𝒢.AuxNs220 a X L ξ → 𝒮.AuxNs32 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.aux_sym_8954 X L ϑ →
  algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.AuxNs315 c' t (𝒢.z.val ϑ) ∧ 𝒮.aux_sym_271 c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.auxDef_7086 c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.aux_sym_6674 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.aux_decl_392 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.aux_decl_392 c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def algHomCardDef_2 : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  algHomDef_269 𝒮 c t ϑ ξ → algHomCardDef_4 𝒮 c z → 𝒮.aux_decl_392 (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def numberFieldFinrankAlgHomDef_3 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.AuxNs32 ρ g → 𝒮.AuxNs91 ρ c e →
  𝒮.AuxNs315 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.aux_sym_271 (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    aux_sym_6190 (2 ^ G g) x ∨ numberFieldMvpolyFinrankDef_104 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def AuxNs6163 : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, ringHomComplexNormDef_3 ((N + 2) ^ 4 * h) (D * x)

def AuxNs5673 : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_step_41793 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, ringHomComplexNormDef_3 b (z i k)) → 𝒮.aux_decl_392 c t₀ h_step_41793 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, ringHomComplexNormDef_3 (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.aux_decl_392 c t₀ h_step_41793 fun p k => (z' p k : E)

def AuxNs5999 : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ h_step_41793 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.AuxNs26 ρ (algebraMap ℚ E ∘ c) n z q t₀ h_step_41793 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, ringHomComplexNormDef_3 b (D * (q i I l k).coeff α)) → ringHomComplexNormDef_3 (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.AuxNs315 (algebraMap ℚ F ∘ c) t ϑ →
    numberFieldPlaceMvpolyDef_27 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def numberFieldAlgHomCardDef : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → numberFieldMvpolyFinrankDef_104 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ algHomCardDef_4 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.AuxNs315 (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, numberFieldPlaceMvpolyDef_27 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def AuxNs6816 : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.aux_sym_271 c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → AuxNs332 ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.aux_decl_392 c t ϑ z →
  (∀ b, numberFieldPlaceMvpolyDef_27 𝒮 ρ c t ϑ (z b) Λ) → placeMatrixExpDef x V A Λ

def mvpolyMatrixCardDef_4 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, aux_sym_270 X (size L) (ρ i)) → AuxNs332 ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    aux_sym_270 X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.AuxNs220 a X (L + aux_sym_4185 a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.AuxNs1374 a X L 3 → ∀ i, 𝒢.aux_sym_6674 𝒢.D ξ (j i) = A i)

def AuxNs2623 : Prop := derivationMvpolyLogDef → mvpolyAlgHomLogDef
def AuxNs714 : Prop := auxDef_8382 → (∀ a, AuxNs321 a (aux_sym_6031 a)^[729]) → derivationMvpolyLogDef → auxDef_230 → mvpolyAlgHomLogDef → logAevalDef
def AuxNs2382 : Prop := AuxNs105.AuxNs6835.AuxNs285.AuxNs4123 → derivationMvpolyLogDef → sumDef_148 → mvpolyAlgHomLogDef → algHomLogCardDef
def AuxNs1612 : Prop := auxDef_8382 → AuxNs333.AuxNs228 → AuxNs333.sumDef_136 → ∀ a G G', AuxNs57 a G G' →
  cardDef_62 a G → mvpolyCardCoeffDef_5 a G → mvpolyCardAevalDef_4 a G → numberFieldFinrankAlgHomDef_3 a G'
def AuxNs2365 : Prop := AuxNs6163 → AuxNs5673 → AuxNs5999 → numberFieldAlgHomCardDef
def AuxNs2115 : Prop := derivationMvpolyLogDef → auxDef_10347 → mvpolyAlgHomFinsetDef_7 → mvpolyMatrixCardDef_4
def AuxNs1850 : Prop := auxDef_8382 → derivationMvpolyLogDef → mvpolyMatrixCardDef_4 → logAevalDef → algHomLogCardDef → algHomCardDef_2 →
  (∀ a, numberFieldFinrankAlgHomDef_3 a (aux_sym_6031 a)^[9 ^ 5]) → numberFieldAlgHomCardDef → AuxNs6816 → auxDef_218
def AuxNs3447 : Prop := aux_sym_6479.aux_sym_340.AuxNs5228 → cardDef_77

end aux_sym_5167.V.AuxNs1303
