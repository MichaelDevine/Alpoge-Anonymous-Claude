import Proofs.Metric.DistExpNnrealDefs

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

def expDef_54 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), AuxStruct28 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def auxDef_7559 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), AuxStruct28 S b C J t Q → (auxDef_14240 S b J t Q).AuxNs2514
def auxDef_3154 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), AuxStruct28 S b C J t Q → (auxDef_14240 S b J t Q).nnrealCardSumDef_6
def auxDef_2933 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), AuxStruct28 S b C J t Q → (auxDef_14240 S b J t Q).distExpNnrealDef_2
def auxDef_3544 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), AuxStruct28 S b C J t Q → (auxDef_14240 S b J t Q).expNnrealDef_8

structure NnrealStruct3 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n) : Prop where
  low : ∀ c y, K.AuxNs1457 c y → c ≤ K.Q ^ 60 → K.S.AuxNs1402 y
  mid : ∀ c y, K.AuxNs1457 c y → c ≤ K.Q ^ 10 → K.aux_sym_7899 y
  fld_2728 : ∀ y, K.aux_sym_7899 y → K.S.AuxNs1402 y
  mono : ∀ c c' y, K.AuxNs1457 c y → c ≤ c' → K.AuxNs1457 c' y
  mv : ∀ (g : aux_sym_4202) y, A.AuxNs1526 y → d.D (g • y) = d.D y ∧ aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 ∧ (∀ c, K.AuxNs1457 c y → K.AuxNs1457 c (g • y)) ∧
    (K.AuxNs3690 y → K.AuxNs3690 (g • y)) ∧ (K.aux_sym_7899 y → K.aux_sym_7899 (g • y))
  box : ∀ c c' y y', K.AuxNs1457 c y → K.AuxNs1457 c' y' → c + c' ≤ K.Q ^ 60 → K.AuxNs1457 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.AuxNs1457 c y → K.AuxNs1457 (N * c) ((N : ℝ≥0) • y)
  aux_sym_5339 : ∀ y, A.AuxNs1526 y → K.AuxNs3690 y → K.AuxNs1457 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.AuxNs1457 c y → A.AuxNs457 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.AuxNs457 T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.AuxNs1457 1 x →
    K.aux_sym_7899 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ∧ K.aux_sym_7899 (x ⊞₂ (N : ℝ≥0) • aux_sym_6440.aux_sym_294 T)
  zero : K.AuxNs1457 0 0
def AuxNs2823 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.AuxNs2514 → NnrealStruct3 K

structure NnrealStruct5 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → auxDef_263) a y e e' i i' c c', K.aux_sym_8586 Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.aux_sym_8586 Z a y e' i' c'
  mv : ∀ (Z : σ → auxDef_263) a y e i c (g : aux_sym_4202), (∀ α, Loc (Z α)) → K.aux_sym_8586 Z a y e i c → K.aux_sym_8586 (auxDef_1178 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → auxDef_263) a y e i c, aux_sym_10349 Z Z' K.π → K.aux_sym_8586 Z a y e (i + 1) c → K.aux_sym_8586 Z' a y e i c
  box : ∀ (Z : σ → auxDef_263) a b y y' e e' i c c', K.aux_sym_8586 Z a y e i c → K.aux_sym_8586 Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.aux_sym_8586 Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → auxDef_263) a y e i c (N : ℕ), K.aux_sym_8586 Z a y e i c → K.aux_sym_8586 Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  aux_sym_5339 : ∀ (Z : σ → auxDef_263) a y e i, K.AuxNs3690 y → K.aux_sym_8586 Z a y e i 1 → K.aux_sym_8586 Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → auxDef_263) i, K.aux_sym_8586 Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.aux_sym_8586 (Z ∘ f) b y e i c → K.aux_sym_8586 Z a y e i c
  aux_sym_1785 : ∀ (Z : σ → auxDef_263) a y e i c, K.aux_sym_8586 Z a y e i c → AuxNs96.auxDef_12039 K.S Z y e (i * K.π) (c * K.μ)
def AuxNs5326 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.AuxNs2514 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], NnrealStruct5 K σ

def cardDef_74 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → auxDef_263) (z : σ → ℝ) (g : aux_sym_4202),
  AuxNs6477 Z z 0 → (∀ α, K.aux_sym_10236 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  AuxStruct302 K.S Z K.π 0 ∧ AuxStruct302 K.S Z (10 * K.π) 0 ∧ (aux_sym_10349 (auxDef_1178 g Z) Z' K.π → AuxStruct302 K.S Z' (10 * K.π) 0)
def distNnrealDef : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), AuxStruct302 K.S Z (10 * K.π) 0 → K.aux_sym_8586 Z a y e i c → K.aux_sym_8586 Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - aux_sym_1573 K.S a b| ≤ e + e' + 1 ∧
  |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - aux_decl_973 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * aux_sym_1573 K.S b 0 + e' * (aux_sym_1573 K.S a 0 + 2 * e) + 1 ∧
  |aux_sym_2804 y.aux_sym_2728 - aux_sym_1573 K.S a 0| ≤ e ∧ |y.aux_sym_181| ≤ e ∧ aux_sym_1573 K.S a a = 0

def expCardDef_2 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → auxDef_263) (z : σ → ℝ), AuxNs163 top bot → Fintype.card B ≤ K.Q → AuxNs6477 Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.aux_sym_10236) ≤ Real.exp (z (top β))) →
  ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (aux_sym_7135 top bot c) Z) (K.π / 4)
def nnrealDef_135 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), AuxNs163 top bot →
  (∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤ aux_sym_5807 (fun j => a (bot β, j)) l) →
  (K.aux_sym_8586 (aux_sym_387 (aux_sym_7135 top bot c) Z) a y e i m ↔ K.aux_sym_8586 Z a y e i m)
def nnrealDef_96 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : AuxStruct196 dep → auxDef_263)
  (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.aux_sym_788.aux_sym_73 β) = 0) →
  (K.aux_sym_8586 (G.aux_sym_53 dep z F) (ξ • G.wt dep s t) y e i m ↔ K.aux_sym_8586 F (ξ • G.wt dep s t) y e i m)
def distDef_3 : Prop := ∀ {A : aux_sym_279} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (pt : A.X q), (∀ α, Loc (Z α)) →
  aux_sym_8306 Z pt id 0 0 ∧ (∀ φ p δ p' δ', aux_sym_8306 Z pt φ p δ → p ≤ p' → δ ≤ δ' → aux_sym_8306 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', aux_sym_8306 Z pt φ p δ → aux_sym_8306 Z pt φ' p' δ' → aux_sym_8306 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (aux_sym_2431 : A.X q), aux_sym_8306 Z pt φ p δ → aux_sym_8306 Z aux_sym_2431 φ p (δ + 2 * dist pt aux_sym_2431)
def AuxNs3586 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.NnrealCardSumStruct2 Z z α γ a y → K.S.AuxNs6603 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.aux_sym_10236 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → aux_sym_8306 (A := A) (q := q) Z ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59)

def auxDef_158 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.logDef_47 C → 1 ≤ R → k ≤ R → A.AuxNs1526 x → aux_sym_10033.AuxNs2652 x R → A.AuxNs457 T → (A.pl q).aux_sym_10069 Λ = 0 →
  (A.pl q).aux_sym_10069 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (aux_sym_2804 x.aux_sym_2728 + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * aux_sym_6129 x.aux_sym_2728 x.aux_sym_2728 - δ * J * aux_sym_2804 x.aux_sym_2728 ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -logDef_120 d q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X → logDef_120 d q Λ x ≤ Y →
  k * AuxNs3026 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + (k : ℝ) ^ 2 / 2 + δ * (2 * aux_sym_2804 x.aux_sym_2728 + k))
def auxDef_855 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A) (J c aux_sym_1384 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : aux_sym_4202)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 K → (A.pl q).aux_sym_10069 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → AuxNs3026 d q p T ≤ J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + aux_sym_1384) →
  (∀ T, AuxNs3026 d q Λ T + J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 - eL ≤ AuxNs3026 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  logDef_89 A q S K ≤ J * c * AuxStruct315.rel S K - AuxNs3026 d q (g • Λ) S - AuxNs3026 d q Λ K + 4 + 2 * aux_sym_1384 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end aux_sym_5167.E.AuxStruct286
