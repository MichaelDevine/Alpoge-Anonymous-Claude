import Proofs.NumberField.NumberFieldMvpolyFinrank48
import Proofs.NumberField.NumberFieldPlaceMvpoly14
import Proofs.NumberField.NumberFieldPlaceMvpoly4
import Proofs.NumberField.NumberFieldPlaceMvpoly22

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 aux_sym_1727 Lift AuxNs156 AuxNs5983 aux_sym_388 aux_sym_6190 aux_sym_9536 AuxNs6360 AuxNs3351 AuxNs332 matrixDetDef_2
  auxDef_4018 auxDef_12278 AuxNs343 numberFieldDef_146 numberFieldSumDef_3 mvpolyCardDef_13)
open aux_sym_5167.V.aux_sym_7037.Field (AuxNs302 AuxNs1384)
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946 (auxDef_5423)
open aux_sym_5167.V.AuxNs417 (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def numberFieldFinrankFinsetDef_12 : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), AuxNs302 g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, aux_sym_9536 g y (ξ β i)) → (∀ β, aux_sym_7846 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → auxDef_26 (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ aux_sym_5267 (fun β => z.val (aux_sym_7846 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          mvpolyDef_257 (G g₁) (r * J) fun i => z.val (X.T i)

def intermediateFieldNumberFieldDerivationDef_4 : Prop := ∀ (g : ℕ) (X : AuxStruct16) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), AuxNs302 g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aux_sym_1508 : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, aux_sym_9536 g y (ι (u a i))) → (∀ a, aux_sym_7846 aux_sym_1508 (u a) ≠ 0 ∧ aux_sym_9536 g y (ι (aux_sym_7846 aux_sym_1508 (u a)))) →
    ∃ 𝒢 : Finset X.K, AuxNs1384 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : AuxStruct13 X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        auxDef_26 (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          aux_sym_5267 (fun β => z.val (ι (aux_sym_7846 aux_sym_1508 (u β)))) (fun β i => z.val (ι (u β i))) a b →
          mvpolyDef_257 (G g) (r * J) fun i => z.val (X.T i)

def numberFieldMvpolyCardDef_4 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : AuxNs343 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → S.AuxNs32 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), AuxNs332 ρ x v → S.aux_sym_6738 c (x ∘ .inl) → aux_sym_7037.numberFieldDef_210 g x v →
        auxDef_26 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        aux_sym_6190 (G g) (x ∘ .inl) ∨ aux_sym_6190 (G g) (S.aux_decl_202 c (x ∘ .inl)) ∨
          mvpolyDef_257 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def AuxNs345 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : AuxNs343 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → S.AuxNs32 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), AuxNs332 ρ x v → S.aux_sym_6738 c (x ∘ .inl) → aux_sym_7037.numberFieldDef_210 g x v →
        auxDef_26 (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        aux_sym_6190 (G g) (x ∘ .inl) ∨ ∃ (S' : AuxNs343 σ) (c' : S'.γ → F), S'.AuxNs32 (G g) ∧ S'.aux_sym_6738 c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def numberFieldMvpolyCardDef : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, aux_sym_388 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), AuxNs332 ρ x v → aux_sym_7037.numberFieldDef_210 g x v →
      auxDef_26 (G g) F ≤ ∑ l, ht (x l) → aux_sym_6190 (G g) (x ∘ .inl)

def numberFieldPlaceMvpolyDef_17 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, aux_sym_388 g (ρ i)) → (∀ k, aux_sym_388 g (p k) ∧ aux_sym_388 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      AuxNs332 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      aux_sym_6190 (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDetDef_2 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_2 u v' (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * auxDef_26 (G g) F

def AuxNs6893 : Prop := ∀ (g : ℕ) (P : aux_sym_4157.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), auxDef_4018 g P T → auxDef_5423 P T → card B ≤ g → (∀ β i, AuxNs6360 g P.x (u β i)) →
  (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (aux_sym_6190 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * auxDef_26 (G g) F

def aux_sym_6409 : Prop :=
  ∀ (g : ℕ) (P : aux_sym_4157.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_5423 P T → auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + auxDef_26 (G g) F

def AuxNs2704 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.auxDef_12805 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, AuxNs2565.aux_sym_270 S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x → S.aux_sym_6190 (G n) x ∨
      logHeight (S.aux_decl_650 v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * auxDef_26 (G n) F
end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_5167.V
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 aux_sym_1727 Lift AuxNs156 numberFieldDef_146 numberFieldSumDef_3 mvpolyCardDef_13)

def finsetSumDef_54 (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def auxDef_3659 (B : ℕ → ℕ) : ℕ → ℕ := aux_sym_1727^[7] (finsetSumDef_54 B)

def AuxNs4113 : Prop := numberFieldFinrankLogDef_28 → ∀ B, auxDef_14062 B → aux_sym_8606 (finsetSumDef_54 B) ∧ auxDef_14062 (finsetSumDef_54 B)
def auxDef_1600 : Prop := numberFieldDef_42 → ∀ G G', Lift G G' → aux_sym_7037.AuxNs32.AuxNs263 G → aux_sym_7037.Field.cardDef_16 G →
  numberFieldMvpolyFinrankDef_95 G → numberFieldFinrankFinsetDef_12 G'
def auxDef_8337 : Prop := numberFieldFinrankLogDef_28 → AuxNs296.numberFieldFinrankSumDef_6 → ∀ G G', Lift G G' → aux_sym_7037.AuxNs32.AuxNs263 G →
  aux_sym_7037.Field.numberFieldFinsetSumDef_3 G → aux_sym_7037.Field.intermediateFieldDerivationRingHomDef_4 G → numberFieldFinrankFinsetDef_12 G → intermediateFieldNumberFieldDerivationDef_4 G'
def auxDef_3836 : Prop := numberFieldFinrankLogDef_28 → aux_sym_7037.Field.auxDef_1953 → ∀ G G', Lift G G' → aux_sym_7037.AuxNs32.AuxNs263 G → mvpolyCardDef_13 G →
  aux_sym_7037.Field.mvpolyCardAevalDef_3 G → aux_sym_7037.Field.aevalDef_24 G → intermediateFieldNumberFieldDerivationDef_4 G → numberFieldMvpolyCardDef_4 G'
def auxDef_9135 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', AuxNs156 1 G G' → numberFieldDef_146 G → numberFieldMvpolyCardDef_4 G → AuxNs345 G'
def auxDef_3368 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', AuxNs156 1 G G' → AuxNs345 G → numberFieldMvpolyCardDef G'
def auxDef_4750 : Prop := numberFieldFinrankLogDef_28 → AuxNs296.numberFieldSumDef_6 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → mvpolyCardDef_13 G →
  numberFieldMvpolyCardDef G → numberFieldSumDef_15 G'
def auxDef_10179 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → numberFieldSumDef_15 G → numberFieldPlaceMvpolyDef_17 G'
def AuxNs971 : Prop := numberFieldFinrankLogDef_28 → AuxNs417.auxDef_6606 → ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_17 G →
  aux_sym_7037.aux_sym_8946.numberFieldPlaceFinrankDef_6 G → aux_sym_7037.aux_sym_8946.aux_sym_8613 G → AuxNs2704 G'
def AuxNs5556 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', Lift G G' → AuxNs2704 G → AuxNs2475 G'
def auxDef_838 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_17 G → numberFieldPlaceFinrankDef_30 G'
def AuxNs5655 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', Lift G G' → aux_sym_7037.aux_sym_8946.AuxNs5565 G → AuxNs2475 G →
  AuxNs1390 G'
def AuxNs5156 : Prop := numberFieldFinrankLogDef_28 → ∀ G G', Lift G G' → aux_sym_7037.AuxNs32.AuxNs263 G → aux_sym_7037.Field.numberFieldFinsetSumDef_3 G →
  numberFieldSumDef_15 G → AuxNs6893 G'
def AuxNs900 : Prop := numberFieldFinrankLogDef_28 → AuxNs6103.AuxNs5265 → AuxNs6103.numberFieldFinrankAevalDef_3 → ∀ G G', Lift G G' →
  aux_sym_7037.AuxNs32.AuxNs263 G → aux_sym_7037.Field.aevalDef_24 G → aux_sym_7037.aux_sym_8946.AuxNs4517 G → AuxNs6893 G → aux_sym_6409 G'
def auxDef_12237 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ G, aux_sym_6409 G → AuxNs2905 G
def AuxNs3642 : Prop := aux_sym_7037.computableDef_3 → ∀ B, Computable B → Computable (auxDef_3659 B)
def auxDef_9222 : Prop := ∀ G, AuxNs2905 G → logDef_151

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
