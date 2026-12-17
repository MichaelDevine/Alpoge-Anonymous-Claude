import Proofs.NumberField.NumberFieldPlaceMvpoly122
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs12
import Proofs.NumberField.NumberFieldPlaceMvpoly127
import Proofs.NumberField.NumberFieldPlaceMvpoly129

noncomputable section

namespace aux_sym_4781.AuxNs508

open _root_.aux_sym_4157 NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.numberFieldPlaceMvpolyDef_17 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (ρ i)) →
    (∀ k, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (p k) ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 u v' (a w) ≠ 0) → (∀ w, aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 u v' (b w) ≠ 0) →
        aux_sym_5167.V.aux_sym_5267 (aux_sym_5167.V.aux_sym_7037.matrixDetDef_2 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.numberFieldPlaceFinrankDef_6 : Prop :=
  ∀ (S : AuxNs417.System) (lead : S.B → S.σ), S.auxDef_12805 lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.mvpolyMatrixSumDef_7 x v → S.auxDef_708 lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixDetDef_36 lead x v (a w) ≠ 0) ∧
        (∀ w, S.matrixDetDef_36 lead x v (b w) ≠ 0) ∧
        logHeight (S.aux_decl_650 v) ≤
          aux_sym_5167.V.aux_sym_5267 (S.matrixDetDef_36 lead x v) (S.aux_sym_10585 lead x) a b +
          ∑ s, AuxNs2565.numberFieldDef_113 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.aux_sym_8613 : Prop :=
  ∀ (S : AuxNs417.System) (lead : S.B → S.σ) (g : ℕ), S.auxDef_12805 lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.auxDef_708 lead x →
      (aux_sym_5167.V.aux_sym_7037.aux_sym_6190 g fun t : S.aux_sym_311 lead => x (.inl t)) → S.aux_sym_6190 (G g) x

def cardDef_118 : Prop :=
  ∀ (S : AuxNs417.System) (lead : S.B → S.σ) (n : ℕ), S.auxDef_12805 lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, AuxNs2565.aux_sym_270 S.β n (S.ρ i)) → S.AuxNs1022 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs4891 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs5565 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.auxDef_5423 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.aux_sym_1508 j (P.x (T i)) = if i = j then 1 else 0

def _root_.aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs6893 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → aux_sym_5167.V.aux_sym_7037.aux_sym_8946.auxDef_5423 P T →
    card B ≤ g → (∀ β i, aux_sym_5167.V.aux_sym_7037.AuxNs6360 g P.x (u β i)) → (∀ β, P.aux_sym_10671 (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          aux_sym_5167.V.aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceFinsetDef_11 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m k f), f ≠ 0 → aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T →
    aux_sym_5167.V.aux_sym_7037.aux_sym_8946.auxDef_5423 P T → aux_sym_5167.V.aux_sym_7037.auxDef_12278 g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      aux_sym_5167.V.aux_sym_7037.Field.AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, aux_sym_5167.V.aux_sym_7037.AuxNs6360 g P.x (u a i)) ∧
      (∀ a, P.aux_sym_10671 (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : aux_sym_5167.V.AuxStruct13 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.aux_sym_10671 (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (aux_sym_7233 : Fin m → InfinitePlace F → Fin n) (h_step_19602 : Fin m → FinitePlace F → Fin n),
          aux_sym_5167.V.AuxNs6103.NumberFieldPlaceISupStruct k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.aux_sym_10671 (u a))) (fun a i => z.val (u a i))
            (aux_sym_5167.V.AuxNs6103.numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602

def numberFieldMvpolyFinrankDef_26 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    aux_sym_5167.V.aux_sym_7037.aux_sym_8946.auxDef_5423 P T → aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → aux_sym_5167.V.aux_sym_7037.auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 P.x y →
      aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs5666.AuxNs1919 : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), aux_sym_5167.V.aux_sym_7037.AuxNs4315 g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs5666.numberFieldMvpolyFinrankDef_101 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, aux_sym_5167.V.aux_sym_7037.AuxNs6360 g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 P.x y →
        aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs5666.numberFieldFinrankLogDef_73 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m 0 f), aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → aux_sym_5167.V.aux_sym_7037.auxDef_12278 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, aux_sym_5167.V.aux_sym_7037.AuxNs6360 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 P.x y →
      aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.logSumDef_13 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs5666.numberFieldFinrankLogDef_85 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : aux_sym_5167.V.AuxNs6103.aux_sym_280 P m 0 f), aux_sym_5167.V.aux_sym_7037.auxDef_4018 g P T → aux_sym_5167.V.aux_sym_7037.auxDef_12278 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, aux_sym_5167.V.aux_sym_7037.AuxNs6360 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), aux_sym_5167.V.aux_sym_7037.AuxNs3351 P.x y →
      aux_sym_5167.V.aux_sym_7037.aux_sym_6190 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.logSumDef_13 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end aux_sym_4781.AuxNs508
