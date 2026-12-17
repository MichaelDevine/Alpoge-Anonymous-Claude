module
public import Proofs.NumberField.NumberFieldMvpolyPoly31
public import Proofs.NumberField.NumberFieldPlaceMvpoly48
public import Proofs.NumberField.NumberFieldPlaceMvpoly14
public import Proofs.NumberField.NumberFieldMvpolyFinrank63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.AuxNs6103
open Fintype (card)

def mvpolyAevalDef_17 (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → auxDef_4018 g P T → auxDef_12278 g 𝒞 →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, AuxNs3351 P.x y →
      aux_sym_6190 (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.logSumDef_13 y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def auxDef_3398 : Prop :=
  mvpolyAevalDef_17 (fun g => aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def mvpolyOptionAevalDef_19 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → aux_sym_388 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        aux_sym_388 (aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (aux_sym_8097 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def placeMvpolyCardDef_2 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, aux_sym_388 (2 ^ 2 ^ g) (ρ i)) → (∀ k, aux_sym_388 g (p k) ∧ aux_sym_388 g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      AuxNs332 ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      aux_sym_6190 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, matrixDetDef_2 u v' (a w) ≠ 0) → (∀ w, matrixDetDef_2 u v' (b w) ≠ 0) →
        aux_sym_5267 (matrixDetDef_2 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def auxDef_11552 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  aux_sym_388 g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ aux_sym_388 (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def auxDef_12676 (e : ℕ) (P : Pair) {F : Type} [Field F] (z : AuxStruct13 P.K F) : Prop :=
  ∀ f, AuxNs6360 e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def auxDef_11679 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → auxDef_4018 g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
    ∃ z : AuxStruct13 P.K F, auxDef_12676 g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def mvpolyOptionAevalDef_15 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), auxDef_4018 g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, aux_sym_388 ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (auxDef_5423 P T → (∀ u j, AuxNs6360 g P.x u → AuxNs6360 (G g) P.x (P.aux_sym_1508 j u)) ∧
    ∀ u, (∀ i, AuxNs6360 g P.x (u i)) → AuxNs6360 (G g) P.x (P.aux_sym_10671 u))

def numberFieldPlaceAevalDef : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : AuxNs6103.aux_sym_280 P m k f), f ≠ 0 → auxDef_4018 g P T → auxDef_5423 P T → auxDef_12278 g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, AuxNs6360 (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, AuxNs6360 g P.x (u a i)) ∧ (∀ a, P.aux_sym_10671 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 P.K F), auxDef_12676 (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.aux_sym_10671 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (aux_sym_7233 : Fin m → InfinitePlace F → Fin n) (h_step_19602 : Fin m → FinitePlace F → Fin n),
        NumberFieldPlaceISupStruct k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.aux_sym_10671 (u a)))
          (fun a i => z.val (u a i)) (numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602

def cardDef_64 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), auxDef_4018 g P T → auxDef_5423 P T → card B ≤ g ^ 3 → (∀ β i, AuxNs6360 g P.x (u β i)) →
  (∀ β, P.aux_sym_10671 (u β) ≠ 0) → ∀ z : AuxStruct13 P.K ℚ, auxDef_12676 (G g) P z →
    (aux_sym_6190 (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def auxDef_6488 : Prop := ∀ E, placeMvpolyCardDef E → placeMvpolyCardDef_2 fun g => E ((g + 1) ^ 3) + 1
def auxDef_4948 : Prop := ∀ E G, Monotone G → numberFieldPlaceFinrankDef_6 G → placeMvpolyCardDef_2 E →
  auxDef_11552 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def auxDef_632 : Prop := AuxNs333.mvpolyAevalDef_2 → AuxNs5565 fun g => 2 ^ (10 * (g + 2) ^ 3)
def auxDef_5984 : Prop := auxDef_8382 → AuxNs3273 numberFieldPlaceFinrankDef_6 → auxDef_6488 → auxDef_4948 →
  (AuxNs5565 fun g => 2 ^ (10 * (g + 2) ^ 3)) → auxDef_10475 → mvpolyOptionAevalDef_19
def auxDef_4708 : Prop := ∀ a G G', AuxNs57 a G G' → mvpolyOptionAevalDef_15 G → AuxNs5243 a G → auxDef_11679 a G'
def auxDef_13379 : Prop := ∀ a G G', AuxNs57 a G G' → mvpolyOptionAevalDef_15 G → numberFieldPlaceAevalDef G'
def auxDef_1286 : Prop := ∀ E a G G', AuxNs57 a G G' → mvpolyOptionAevalDef_15 G → placeMvpolyCardDef_2 E →
  cardDef_64 (fun g => E (2 * (g + 1) ^ 4)) G'
def auxDef_3692 : Prop := auxDef_8382 → AuxNs5265 → numberFieldFinrankAevalDef_3 → AuxNs3273 mvpolyOptionAevalDef_15 → AuxNs3273 AuxNs4380 →
  auxDef_6250 → auxDef_4708 → auxDef_13379 → auxDef_1286 → auxDef_6488 → auxDef_10475 →
  mvpolyAevalDef_17 (fun g => aux_sym_8097 3 (10 ^ 23 * (g + 1) ^ 60)) auxDef_5423
def auxDef_11810 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ E q, mvpolyAevalDef_17 E auxDef_5423 → mvpolyAevalDef_17 E q

end aux_sym_5167.V.AuxNs391
