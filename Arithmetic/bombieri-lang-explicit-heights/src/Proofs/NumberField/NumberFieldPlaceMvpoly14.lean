module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.NumberField.NumberFieldPlaceMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs417 aux_sym_5167.V.AuxNs6103
open Fintype (card)
variable (G : ℕ → ℕ)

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
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldPlaceFinrankDef_6 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.auxDef_12805 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v →
    S.auxDef_3065 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0) ∧
      logHeight (S.aux_decl_650 v) ≤ aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b +
        ∑ s, AuxNs2565.numberFieldDef_113 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def aux_sym_8613 : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.auxDef_12805 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.auxDef_3065 lead x →
    (aux_sym_6190 g fun t : S.aux_sym_311 lead => x (.inl t)) → S.aux_sym_6190 (G g) x

def AuxNs2704 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.auxDef_12805 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, AuxNs2565.aux_sym_270 S.β n (S.ρ i)) → S.AuxNs1022 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def AuxNs1745 : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.auxDef_12805 lead → S.AuxNs1022 lead ε e C) → S.AuxNs203 ε e C

def AuxNs4891 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ aux_sym_388 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ aux_sym_388 (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def AuxNs5565 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ aux_sym_388 g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def auxDef_5423 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.aux_sym_1508 j (P.x (T i)) = if i = j then 1 else 0

def AuxNs6893 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), auxDef_4018 g P T → auxDef_5423 P T → card B ≤ g → (∀ β i, AuxNs6360 g P.x (u β i)) →
  (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (aux_sym_6190 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs4517 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : AuxNs6103.aux_sym_280 P m k f), f ≠ 0 → auxDef_4018 g P T → auxDef_5423 P T → auxDef_12278 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ AuxNs1384 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, AuxNs6360 g P.x (u a i)) ∧ (∀ a, P.aux_sym_10671 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.aux_sym_10671 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (aux_sym_7233 : Fin m → InfinitePlace F → Fin n) (h_step_19602 : Fin m → FinitePlace F → Fin n),
        NumberFieldPlaceISupStruct k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.aux_sym_10671 (u a)))
          (fun a i => z.val (u a i)) (numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602

def aux_sym_6409 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_5423 P T → auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxDef_4750 : Prop := AuxNs296.numberFieldSumDef_6 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → mvpolyCardDef_13 G → numberFieldMvpolyCardDef G →
  numberFieldSumDef_15 G' (auxDef_4561 G')
def auxDef_10179 : Prop := ∀ G G', Lift G G' → numberFieldSumDef_3 G → numberFieldSumDef_15 G (auxDef_4561 G) → numberFieldPlaceMvpolyDef_17 G'
def auxDef_1643 : Prop := ∀ G G', Lift G G' → numberFieldPlaceFinrankDef_6 G'
def auxDef_11156 : Prop := ∀ G G', Lift G G' → aux_sym_8613 G'
def AuxNs971 : Prop := auxDef_6606 → ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_17 G → numberFieldPlaceFinrankDef_6 G →
  aux_sym_8613 G → AuxNs2704 G'
def AuxNs5556 : Prop := AuxNs1745 → ∀ G G', Lift G G' → AuxNs2704 G → AuxNs2565.AuxNs2475 G' (auxDef_4561 G')
def auxDef_838 : Prop := ∀ G G', Lift G G' → numberFieldPlaceMvpolyDef_17 G → numberFieldPlaceFinrankDef_30 G' (auxDef_4561 G')
def auxDef_12539 : Prop := ∀ G G', Lift G G' → numberFieldPlaceFinrankDef_30 G (auxDef_4561 G) → AuxNs587 G' G'
def auxDef_9880 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs4891 G'
def auxDef_12287 : Prop := ∀ G G', Lift G G' → AuxNs4891 G → AuxNs5565 G'
def AuxNs5655 : Prop := ∀ G G', Lift G G' → AuxNs5565 G → AuxNs2565.AuxNs2475 G (auxDef_4561 G) →
  AuxNs1390 G' (auxDef_4561 G')
def AuxNs5156 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → numberFieldFinsetSumDef_3 G → numberFieldSumDef_15 G (auxDef_4561 G) →
  AuxNs6893 G'
def auxDef_11587 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs4517 G'
def AuxNs900 : Prop := AuxNs5265 → numberFieldFinrankAevalDef_3 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → aevalDef_24 G →
  AuxNs4517 G → AuxNs6893 G → aux_sym_6409 G'
def auxDef_12237 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ G, aux_sym_6409 G → AuxNs2905 G (auxDef_4561 G)

end aux_sym_5167.V.aux_sym_7037.aux_sym_8946
