import Proofs.IntermediateField.IntermediateFieldValuationDerivation62
import Proofs.NumberField.NumberFieldPlaceMvpoly122
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly137
import Proofs.NumberField.NumberFieldPlaceMvpoly129

noncomputable section

namespace aux_sym_4781.AuxNs508.Field

open _root_.aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)
open aux_sym_4781.AuxNs6735 (mvpolyPolyCoeffDef aux_decl_31)

structure CardStruct2 (g : ℕ) (X : IntermediateFieldDerivationStruct) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = aux_sym_5167.V.aux_sym_7037.gen c
  top : aux_sym_5167.V.aux_sym_7037.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (c j)) ∧ (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (w l)) ∧
    ∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (X.T i)

def _root_.aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y x

variable (G : ℕ → ℕ)

def AuxNs5184 : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      aux_sym_5167.V.aux_sym_7037.gen w = ⊤ ∧ aux_sym_5167.V.aux_sym_7037.AuxNs3351 w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def AuxNs6622 : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T ρ x → aux_sym_5167.V.aux_sym_7037.mvpolyFinsetAevalDef_14 T ρ w

def _root_.aux_sym_5167.V.aux_sym_7037.Field.mvpolyCardAevalDef_3 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : AuxNs6132 σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) → S.AuxNs597 g →
        aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v →
        S.mvpolyAevalDef c (x ∘ .inl) →
      ∃ (X : IntermediateFieldDerivationStruct) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          CardStruct2 (G g) X (S.auxDef_6880 c' (x' ∘ .inl)) c' x' ∧
          aux_sym_5167.V.aux_sym_7037.AuxNs3351 (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def auxDef_1953 : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), aux_sym_5167.V.aux_sym_7037.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ aux_sym_1508 : Basis σ K (Derivation ℚ K K), aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x fun s l => aux_sym_1508 s (x l)

def _root_.aux_sym_5167.V.aux_sym_7037.Field.aevalDef_24 : Prop :=
  ∀ (E : aux_sym_5167.V.aux_sym_7037.AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.AuxStruct302 g w → aux_sym_5167.V.aux_sym_7037.gen w = ⊤ → aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 w w' → aeval w' h ≠ 0 →
        ∃ z : aux_sym_5167.V.AuxStruct13 E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def numberFieldFinsetSumDef_3 : Prop :=
  ∀ (E : aux_sym_5167.V.aux_sym_7037.AuxNs1828) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.AuxStruct302 g w → aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 g E.y S → (∀ f ∈ S, f ∈ aux_sym_5167.V.aux_sym_7037.gen w) → ∃ 𝒢 : Finset E.K,
        aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def derivationDef_91 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      CardStruct2 g X y c w →
      (∀ j, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (D (c j))) → (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (D (X.T i))) →
        ∀ x, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y x → aux_sym_5167.V.aux_sym_7037.aux_sym_9536 (G g) y (D x)

def mvpolyPolyDef_12 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), CardStruct2 g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), aux_sym_5167.V.aux_sym_7037.aux_sym_9536 (G g) y ϑ ∧
        aux_sym_5167.V.aux_sym_7037.AuxNs4315 (G g) W ∧ W.Monic ∧ mvpolyPolyEvalDef_8 c X.T ϑ W = 0 ∧
        mvpolyPolyEvalDef_8 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        mvpolyPolyCoeffDef c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g' y x → ∃ q a,
          aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g') q ∧ aux_sym_5167.V.aux_sym_7037.AuxNs4315 (G g') a ∧
          aux_sym_416 c X.T q ≠ 0 ∧ aux_sym_416 c X.T q * x = mvpolyPolyEvalDef_8 c X.T ϑ a

def mvpolyOptionDef_18 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), CardStruct2 g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (η i) ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (η' i)) →
        aux_sym_10671 X.D η ≠ 0 → aux_sym_10671 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) P ∧
            aux_sym_416 c (fun o => o.elim (η' i₀) η) P = 0 ∧
            aux_sym_416 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            aux_sym_416 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            aux_sym_10671 X.D η' * η' i₀ * aux_sym_416 c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(aux_sym_10671 X.D η * η i₀ *
                aux_sym_416 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def cardProdDef_2 : Prop :=
  ∀ (X : IntermediateFieldDerivationStruct), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, aux_sym_10671 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ aux_sym_10671 X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, aux_sym_10671 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def cardDef_16 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), CardStruct2 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ξ β i)) → (∀ β, aux_sym_10671 X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : aux_sym_8528.AuxNs6735 γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), cardDef_18 (G g) 𝓜 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_9536 (G g) y ϑ ∧
          (∀ f, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 (G g) y (v f)) ∧ mvpolyPolyIdealDef_13 𝓜 (aux_decl_31 c) ∧
          mvpolyPolyIdealDef_10 𝓜 (aux_decl_31 c) ∧ aux_sym_416 c X.T 𝓜.dl ≠ 0 ∧
          mvpolyPolyEvalDef_8 c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, aux_sym_416 c X.T 𝓜.dl * v f = mvpolyPolyEvalDef_8 c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.aux_sym_4184 β') * aux_sym_10671 X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def numberFieldFinrankFinsetDef_12 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), CardStruct2 g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ξ β i)) → (∀ β, aux_sym_10671 X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : aux_sym_5167.V.AuxStruct13 X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  aux_sym_5167.V.aux_sym_5267
                      (fun β => z.val (aux_sym_10671 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  aux_sym_4781.mvpolyDef_267 (G g₁) (r * J) fun i => z.val (X.T i)

def intermediateFieldDerivationRingHomDef_2 : Prop :=
  ∀ (X : IntermediateFieldDerivationStruct) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = aux_sym_5167.V.aux_sym_7037.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, AuxNs5957.intermediateFieldDerivationDef X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (AuxNs5957.aux_sym_10671 aux_sym_1508 u)

def finsetDef_420 : Prop :=
  ∀ (E : aux_sym_5167.V.aux_sym_7037.AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.AuxStruct302 g c → E.AuxStruct302 g y → aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g E.y ρ →
      IsIntegral (Algebra.adjoin (aux_sym_5167.V.aux_sym_7037.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) E.y S ∧ (∀ a ∈ S, a ∈ aux_sym_5167.V.aux_sym_7037.gen c) ∧
          ∀ (F : Type) [Field F] (z : aux_sym_5167.V.AuxStruct13 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def intermediateFieldDerivationRingHomDef_4 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), CardStruct2 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ι (u a i))) →
        (∀ a, aux_sym_10671 aux_sym_1508 (u a) ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ι (aux_sym_10671 aux_sym_1508 (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : aux_sym_5167.V.AuxStruct13 X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (aux_sym_10671 aux_sym_1508 (u a)))) ≤
                    G g * m * w (z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (aux_sym_10671 aux_sym_1508 (u a)))) ≤
                      m * w (z.val (aux_sym_10671 X.D (ι ∘ u a ∘ e))))

def intermediateFieldNumberFieldDerivationDef_4 : Prop :=
  ∀ (g : ℕ) (X : IntermediateFieldDerivationStruct) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), CardStruct2 g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ι (u a i))) →
        (∀ a, aux_sym_10671 aux_sym_1508 (u a) ≠ 0 ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_9536 g y (ι (aux_sym_10671 aux_sym_1508 (u a)))) →
          ∃ 𝒢 : Finset X.K, aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : aux_sym_5167.V.AuxStruct13 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * aux_sym_5167.V.aux_sym_5267
                      (fun β => z.val (ι (aux_sym_10671 aux_sym_1508 (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    aux_sym_4781.mvpolyDef_267 (G g) (r * J) fun i => z.val (X.T i)

end aux_sym_4781.AuxNs508.Field
