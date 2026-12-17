import Proofs.Metric.ZmodDistNnreal8

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def expSumDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ),
    AuxNs6477 Z z π → AuxStruct302 S Z (π + ∑ α, 2 * Real.exp (n * S.aux_sym_8911 - z α)) 0

def expDef_3 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    AuxStruct302 S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → AuxStruct302 S (aux_sym_6009 Z α γ β χ) p (m + 2 * T)

def matrixZmodSumDef_4 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → auxDef_263) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    AuxStruct302 S Z p m → S.AuxNs6603 m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    AuxStruct302 S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def AuxNs228 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (y y' : A.M.F), S.AuxNs1402 y → S.AuxNs1402 y' →
    S.AuxNs6603 S.aux_sym_5341 fun P => A.aux_sym_139 P y y' ≤ S.η ∧
      dist (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') ≤ S.aux_sym_79 ∧
      dist y y' ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') + S.aux_sym_79 ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ aux_sym_6129 y y' + S.aux_sym_79 ^ 2 / 2

def AuxNs6418 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      auxDef_263) (P : Nat.Primes) (E E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → zmodDef_125 ((P : ℕ) ^ n) Z E p → zmodDef_125 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.aux_sym_2300 (p + p')

def zmodDistNnrealDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → AuxNs2909 (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = aux_sym_1573 S a b ∧ aux_sym_2804 (S.ζ P E a) = aux_sym_1573 S a 0 ∧
      aux_sym_6129 (S.ζ P E a) (S.ζ P E b) = aux_decl_973 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def nnrealSumDef_15 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    aux_sym_1573 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def AuxNs6491 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → AuxNs302 (Z α) (z α) π → S.fld_15 + π + p ≤ 1 / 2 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (⌈(ξ : ℝ) * S.aux_sym_4694⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.aux_sym_10696) ∧
      ∀ P ∈ S.W, ∀ E, zmodDef_125 ((P : ℕ) ^ n) Z E p →
        dist (A.auxDef_6224 P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) + 2

def AuxNs4164 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ AuxNs302 (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.aux_sym_4694⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.aux_sym_4644 → S.fld_15 + π + p ≤ 1 / 2 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ aux_sym_9582 S z a ∧
      AuxNs5071 S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.aux_sym_79)) p
        (2 * aux_sym_9582 S z a / S.η)

def AuxNs3095 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), auxDef_12249 S (fun P E => S.ζ P E a) ∧ auxDef_12249 S fun P E => S.ζ' P E a

def auxDef_6257 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), distDef_20 S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → distDef_20 S Z w y e' p' m'

def auxDef_11776 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ), distDef_20 S Z w y e p m →
          distDef_20 S Z (fun P E => (w P E).aux_sym_2728) y.aux_sym_2728 e p m

def distDef_8 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ), distDef_20 S Z w y e p m → auxDef_12249 S w →
          (∀ α, Loc (Z α)) →
    S.AuxNs6603 m fun P => ∀ (g : aux_sym_4202) E, zmodDef_125 ((P : ℕ) ^ n) (auxDef_1178 g Z) E p →
        dist (A.auxDef_6224 P (g • y)) (w P E) ≤ e

def AuxNs2205 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (g : aux_sym_4202), distDef_20 S Z w y e p m →
          auxDef_12249 S w → (∀ α, Loc (Z α)) → distDef_20 S (auxDef_1178 g Z) w (g • y) e p m

def auxDef_5861 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → auxDef_263) (π : ℝ),
          distDef_20 S Z w y e p m → aux_sym_10349 Z Z' π → distDef_20 S Z' w y e (p - π) m

def distDef_13 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          distDef_20 S Z w y e p m → dist y' y ≤ e' → distDef_20 S Z w y' (e + e') p m

def distDef_16 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (w' : auxDef_2943 A n σ) (e' : ℝ), distDef_20 S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, AuxNs2909 (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        distDef_20 S Z w' y (e + e') p m

def AuxNs1242 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → auxDef_263) (Y : τ → auxDef_263) (v : auxDef_2943 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    distDef_20 S Y v y e p m →
    S.AuxNs6603 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    distDef_20 S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def AuxNs4508 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (w' : auxDef_2943 A n σ) (y' : A.M.F) (e' m' : ℝ),
    distDef_20 S Z w y e p m → distDef_20 S Z w' y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' →
    distDef_20 S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.aux_sym_79) p (m + m' + S.aux_sym_5341)

def distCardDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (w' : auxDef_2943 A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    distDef_20 S Z w y e p m → distDef_20 S Z w' y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' → AuxStruct302 S Z p m'' →
    m + m' + m'' + S.aux_sym_5341 < S.W.card →
    ∃ P ∈ S.W, ∃ E, AuxNs2909 (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.aux_sym_79

def nnrealDef_62 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    AuxNs5071 S Z a y e p m → AuxNs5071 S Z a y.aux_sym_2728 e p m

def nnrealDef_201 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    AuxNs5071 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        AuxNs5071 S Z a y e p m

def expNnrealDef_9 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l) →
    (AuxNs5071 S Z a y e p m → AuxNs5071 S (aux_sym_6009 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (AuxNs5071 S (aux_sym_6009 Z α γ β χ) a y e p m → AuxNs5071 S Z a y e p (m + 2 * T))

def expNnrealProdDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    AuxNs5071 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    AuxNs5071 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def nnrealDef_169 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    AuxNs5071 S Z a y e p m → AuxNs5071 S Z b y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' →
    AuxNs5071 S Z (a + b) (y ⊞₂ y') (e + e' + S.aux_sym_79) p (m + m' + S.aux_sym_5341)

def nnrealDef_25 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    AuxNs5071 S Z a y e p m → AuxNs5071 S Z (ξ • a) (ξ • y) (ξ * e) p m

def distNnrealCardDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    AuxNs5071 S Z a y e p m → AuxNs5071 S Z b y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' → AuxStruct302 S Z p m'' →
    m + m' + m'' + S.aux_sym_5341 < S.W.card →
    |dist y y' - aux_sym_1573 S a b| ≤ e + e' + S.aux_sym_79 ∧
      |aux_sym_6129 y y' - aux_decl_973 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * aux_sym_1573 S b 0 + e' * aux_sym_2804 y + S.aux_sym_79 ^ 2 / 2

def AuxNs1485 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (w : auxDef_2943 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (aux_sym_6520 : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (aux_sym_6520 P)) → (∀ P ∈ S.W, ∀ x, A.auxDef_6224 P (f x) = aux_sym_6520 P (A.auxDef_6224 P x)) →
    distDef_20 S Z w y e p m → distDef_20 S Z (fun P E => aux_sym_6520 P (w P E)) (f y) e p m

def AuxNs5945 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    AuxNs5071 S Z a y e p m → AuxNs5071 S Z b y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' → AuxStruct302 S Z p m'' →
    m + m' + m'' + S.aux_sym_5341 < S.W.card →
    |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - aux_decl_973 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * aux_sym_1573 S b 0 + e' * aux_sym_2804 y + S.aux_sym_79 ^ 2 / 2 + e * e'

def nnrealCardDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    AuxNs5071 S Z a y e p m → AuxStruct302 S Z p m'' → m + m'' < S.W.card →
    |aux_sym_2804 y - aux_sym_1573 S a 0| ≤ e ∧ |aux_sym_2804 y.aux_sym_2728 - aux_sym_1573 S a 0| ≤ e ∧ |y.aux_sym_181| ≤ e

def nnrealSumDef_6 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    AuxNs5071 S Z a y e p m → distDef_20 S Z (fun P E => S.ζ' P E a) y (e + S.aux_sym_4936 * ∑ x, (a x : ℝ)) p m

def auxDef_14129 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (y : A.M.F) (R : ℕ) (g : aux_sym_4202), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.AuxNs1526 (g • y) ∧ aux_sym_10033.AuxNs2652 (g • y) R ∧ d.D (g • y) = d.D y

def nnrealDef_90 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (y : A.M.F) (R k : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R →
    A.AuxNs1526 ((k : ℝ≥0) • y) ∧ aux_sym_10033.AuxNs2652 ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def auxDef_8072 : Prop :=
  expSumDef ∧ expDef_3 ∧ matrixZmodSumDef_4 ∧ AuxNs228 ∧ AuxNs6418 ∧ zmodDistNnrealDef_2 ∧ nnrealSumDef_15 ∧ AuxNs6491 ∧ AuxNs4164 ∧ AuxNs3095 ∧
  auxDef_6257 ∧ auxDef_11776 ∧ distDef_8 ∧ AuxNs2205 ∧ auxDef_5861 ∧ distDef_13 ∧ distDef_16 ∧ AuxNs1242 ∧ AuxNs4508 ∧
      distCardDef_2 ∧
  nnrealDef_62 ∧ nnrealDef_201 ∧ expNnrealDef_9 ∧ expNnrealProdDef ∧ nnrealDef_169 ∧ nnrealDef_25 ∧ distNnrealCardDef_2 ∧ nnrealCardDef ∧ nnrealSumDef_6 ∧
      AuxNs1485 ∧ AuxNs5945 ∧ auxDef_14129 ∧ nnrealDef_90

def cardDef_141 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ),
    aux_sym_25 S b J t → aux_sym_6058 n b C S.c₀ J t → AuxNs6477 Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    AuxStruct302 S Z (π + J⁻¹) 0

def nnrealCardSumDef_3 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → auxDef_263) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    aux_sym_25 S b J t → aux_sym_6058 n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ AuxNs302 (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊t ^ (b + 16)⌋₊ ∧ S.AuxNs1402 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, aux_sym_127 n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      AuxNs5071 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def auxDef_2066 : Prop := cardDef_141 ∧ nnrealCardSumDef_3

end aux_sym_5167.E.aux_sym_96
