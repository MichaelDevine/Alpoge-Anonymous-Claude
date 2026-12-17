import Proofs.NumberField.NumberFieldDistExpDefs6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

structure NnrealStruct3 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) : Prop where
  low : ∀ c y, K.AuxNs1457 c y → c ≤ K.Q ^ 200 → K.S.AuxNs1402 y
  mid : ∀ c y, K.AuxNs1457 c y → c ≤ K.Q ^ 10 → K.aux_sym_7899 y
  fld_2728 : ∀ y, K.aux_sym_7899 y → K.S.AuxNs1402 y
  mono : ∀ c c' y, K.AuxNs1457 c y → c ≤ c' → K.AuxNs1457 c' y
  mv : ∀ (g : aux_sym_4202) y, A.AuxNs1526 y → A.D (g • y) = A.D y ∧ aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 ∧ (∀ c, K.AuxNs1457 c y → K.AuxNs1457 c (g • y)) ∧
    (K.AuxNs3690 y → K.AuxNs3690 (g • y)) ∧ (K.aux_sym_7899 y → K.aux_sym_7899 (g • y))
  box : ∀ c c' y y', K.AuxNs1457 c y → K.AuxNs1457 c' y' → c + c' ≤ K.Q ^ 60 → K.AuxNs1457 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.AuxNs1457 c y → K.AuxNs1457 (N * c) ((N : ℝ≥0) • y)
  aux_sym_5339 : ∀ y, K.AuxNs3690 y → K.AuxNs1457 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.AuxNs1457 c y → A.AuxNs457 (y.step l) ∧ -A.aux_sym_377 (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.AuxNs457 T → -A.aux_sym_377 T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.AuxNs1457 1 x →
    K.aux_sym_7899 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ∧ K.aux_sym_7899 (x ⊞₂ (N : ℝ≥0) • aux_sym_6440.aux_sym_294 T)
  zero : K.AuxNs1457 0 0
def AuxNs2823 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → NnrealStruct3 K

structure NnrealStruct5 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) : Prop where
  mono : ∀ a y e e' i i' c c', K.aux_sym_8586 Z w a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.aux_sym_8586 Z w a y e' i' c'
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → auxDef_263) φ (w' : σ → 𝒜' → A.AuxStruct4) (g : aux_sym_4202) a y e (i i' : ℕ) c,
    (∀ α, Loc (Z α)) → aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z') (i' * K.π) → aux_sym_7624 φ w w' → K.aux_sym_8586 Z w a y e (i + i') c →
    K.aux_sym_8586 Z' w' a (g • y) e i c
  back : ∀ φ ψ (w' : σ → 𝒜 → A.AuxStruct4) (g : aux_sym_4202) a y e i c, (∀ α, Loc (Z α)) → aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) K.π →
    (∀ v, ψ (φ v) = v) → aux_sym_7624 ψ w w' → K.aux_sym_8586 Z w a y e (i + 1) c → K.aux_sym_8586 Z w' a (g⁻¹ • y) e i c
  box : ∀ a b y y' e e' i c c', K.aux_sym_8586 Z w a y e i c → K.aux_sym_8586 Z w b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.aux_sym_8586 Z w (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ a y e i c (N : ℕ), K.aux_sym_8586 Z w a y e i c → K.aux_sym_8586 Z w ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  aux_sym_5339 : ∀ a y e i, K.AuxNs3690 y → K.aux_sym_8586 Z w a y e i 1 → K.aux_sym_8586 Z w ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ i, (∀ P, AuxNs6901 P w) → K.aux_sym_8586 Z w 0 0 0 i 0
  aux_sym_4519 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) y e i m, AuxNs163 top bot →
    (∀ β, c β = 0 ∨ ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤ aux_sym_5807 (fun j => a (bot β, j)) l) →
    (K.aux_sym_8586 Z (auxDef_653 top bot c w) a y e i m ↔ K.aux_sym_8586 Z w a y e i m)
  aux_sym_1785 : ∀ a y e i c, K.aux_sym_8586 Z w a y e i c → K.S.auxDef_12039 Z y e (i * K.π) (c * K.μ)
def AuxNs5326 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4), NnrealStruct5 K Z w
structure AuxStruct280 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) (σ : Type) [Fintype σ] [DecidableEq σ] [AuxNs75 σ] : Prop where
  frame : ∀ P, AuxNs6901 P (K.aux_sym_6674 σ)
  comp : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [AuxNs75 τ] (f : τ → σ), Function.Injective f →
    (∀ β, AuxNs75.int (f β) = AuxNs75.int β) → aux_sym_7624 (fun v => v ∘ Prod.map f id) (K.aux_sym_6674 τ) (K.aux_sym_6674 σ ∘ f)
  add : ∀ (α γ : σ) (u : ℤ), α ≠ γ → AuxNs75.int γ = true →
    aux_sym_7624 (finsetDef_372 (auxDef_2226 α γ u)) (K.aux_sym_6674 σ) (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => (u : A.AuxStruct4)) (K.aux_sym_6674 σ))
  aux_sym_4519 : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), AuxNs163 top bot →
    (∀ v, finsetSumDef_120 top bot (-c) (finsetSumDef_120 top bot c v) = v) ∧ AuxNs3403 (finsetSumDef_120 top bot c) ∧
    ((∀ β, AuxNs75.int (top β) = false ∧ AuxNs75.int (bot β) = true) → ∀ e : B → A.AuxStruct4,
      aux_sym_7624 (finsetSumDef_120 top bot c) (auxDef_653 top bot e (K.aux_sym_6674 σ)) (auxDef_653 top bot (fun β => e β + K.val (c β)) (K.aux_sym_6674 σ)))
def AuxNs4971 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), (∀ (σ : Type) [Fintype σ] [DecidableEq σ] [AuxNs75 σ], AuxStruct280 K σ) ∧
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z z' : ι → K.C → ℤ), auxDef_5215 K dep 0 = K.aux_sym_6674 (AuxStruct196 dep) ∧
    auxDef_1630 K dep 0 = id ∧ (∀ v, auxDef_1630 K dep (-z) (auxDef_1630 K dep z v) = v) ∧ aux_sym_7624 (auxDef_1630 K dep z) (auxDef_5215 K dep z') (auxDef_5215 K dep (z' + z)) ∧
    (∀ P, AuxNs6901 P (auxDef_5215 K dep z)) ∧ auxDef_5215 K dep z =
      auxDef_653 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) (fun β => (β, true)) (fun β => K.val (z (G.aux_sym_788.aux_sym_73 β))) (K.aux_sym_6674 (AuxStruct196 dep))
def AuxNs4176 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] {τ : Type} [Fintype τ] [DecidableEq τ] [AuxNs75 τ] (f : τ → σ)
  (Z : σ × K.C → auxDef_263) (a : σ × Fin n → ℝ≥0) (b : τ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), (∀ α, Loc (Z α)) →
  Function.Injective f → (∀ β, AuxNs75.int (f β) = AuxNs75.int β) → (∀ β j, a (f β, j) = b (β, j)) →
  (∀ x, x.1 ∉ Set.range f → a x = 0) → K.aux_sym_8586 (Z ∘ Prod.map f id) (K.aux_sym_6674 τ) b y e i c → K.aux_sym_8586 Z (K.aux_sym_6674 σ) a y e i c
def nnrealDef_96 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : AuxStruct196 dep × K.C → auxDef_263)
  (z z' : ι → K.C → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ),
  (∀ β, s β ≤ t β ∨ z (G.aux_sym_788.aux_sym_73 β) = z' (G.aux_sym_788.aux_sym_73 β)) →
  K.aux_sym_8586 F (auxDef_5215 K dep z) (ξ • G.wt dep s t) y e i m → K.aux_sym_8586 F (auxDef_5215 K dep z') (ξ • G.wt dep s t) y e i m
def AuxNs2765 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → (∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → auxDef_263) (z : 𝒜 → ℝ) (i : ℕ), AuxNs6477 Z z 0 →
    (∀ α, K.aux_sym_10236 ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i → K.S.AuxStruct302 Z (i * K.π) ∧ K.S.AuxStruct302 Z (K.π / 4)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ × K.C → auxDef_263) (z : σ → ℝ), AuxNs6477 Z (K.aux_decl_311 z) 0 → Fintype.card σ ≤ K.Q ^ 15 →
    ((∀ α, K.aux_sym_10236 ≤ z α) → ∀ i : ℕ, 1 ≤ i → K.S.AuxStruct302 Z (i * K.π)) ∧
    (∀ (α γ : σ) (u : ℤ), α ≠ γ → K.aux_sym_10236 ≤ z γ → |(u : ℝ)| * Real.exp (z γ + K.aux_sym_10236) ≤ Real.exp (z α) →
      ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (finsetDef_372 (auxDef_2226 α γ u)) Z) (K.π / (K.Q : ℝ) ^ 20)) ∧
    ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → K.C → ℤ), AuxNs163 top bot → (∀ β, K.aux_sym_10236 ≤ z (bot β)) →
      (∀ β I, |(c β I : ℝ)| * Real.exp (z (bot β) + K.aux_sym_10236) ≤ Real.exp (z (top β) - K.aux_sym_90 I)) →
      ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 (finsetSumDef_120 top bot c) Z) (K.π / 4)
def distNnrealDef : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → auxDef_263)
  (w : σ → 𝒜 → A.AuxStruct4) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ) (i i' c c' : ℕ), K.S.AuxStruct302 Z ((10 : ℕ) * K.π) →
  K.aux_sym_8586 Z w a y e i c → K.aux_sym_8586 Z w b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 → |dist y y' - aux_sym_1573 K.S a b| ≤ e + e' + 1 ∧
  |aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 - aux_decl_973 K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * aux_sym_1573 K.S b 0 + e' * (aux_sym_1573 K.S a 0 + 2 * e) + 1 ∧
  |aux_sym_2804 y.aux_sym_2728 - aux_sym_1573 K.S a 0| ≤ e ∧ |y.aux_sym_181| ≤ e ∧ aux_sym_1573 K.S a a = 0
def distDef_3 : Prop := ∀ {X : Type} [MetricSpace X] [MulAction aux_sym_4202 X] [IsIsometricSMul aux_sym_4202 X] {σ : Type} [Fintype σ] (Z : σ → auxDef_263)
  (pt : X), (∀ α, Loc (Z α)) → aux_sym_8306 Z pt id 0 0 ∧ (∀ φ p δ p' δ', aux_sym_8306 Z pt φ p δ → p ≤ p' → δ ≤ δ' → aux_sym_8306 Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', aux_sym_8306 Z pt φ p δ → aux_sym_8306 Z pt φ' p' δ' → aux_sym_8306 Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (aux_sym_2431 : X), aux_sym_8306 Z pt φ p δ → aux_sym_8306 Z aux_sym_2431 φ p (δ + 2 * dist pt aux_sym_2431)
def nnrealCardSumDef_6 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] (Z : σ × K.C → auxDef_263) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  AuxNs6477 Z (K.aux_decl_311 z) 0 → (∀ α, K.AuxNs32 (AuxNs75.int α) (z α)) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.AuxNs3690 y ∧ K.aux_sym_8586 Z (K.aux_sym_6674 σ) a y (K.aux_sym_5656 60) 100 1 ∧ A.D y ≤ K.aux_decl_372 z a + K.aux_sym_5656 60 * K.lam * K.J
def AuxNs801 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z : 𝒜 → auxDef_263)
  (w w' : σ → 𝒜 → A.AuxStruct4) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (N : Fin K.k → ℤ) (g : Fin K.k → aux_sym_4202)
  (φ : Fin K.k → (𝒜 → ℤ) → 𝒜 → ℤ), (∀ l, Loc (Z l)) → α ≠ γ → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
  Function.Injective N → (∀ v, |N v| ≤ K.k) → K.AuxNs3690 y → K.aux_sym_8586 Z w a y (K.aux_sym_5656 60) 100 1 → (∀ P, AuxNs6901 P w') →
  (∀ v, aux_sym_10349 (auxDef_1178 (g v) Z) (aux_sym_387 (φ v) Z) K.π ∧
    aux_sym_7624 (φ v) w (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.AuxStruct4)) w')) →
  ∃ C : A.AuxStruct209 K.k K.ρ₀ K.k N fun v => g v • y, ∑ v, A.D (g v • y) = K.k * A.D y ∧ ∀ s : A.AuxStruct4, aux_sym_2211 s ≤ 3 * K.J →
    (∀ v, s ≠ N v) → K.aux_sym_8586 Z (auxDef_653 (fun _ : Unit => α) (fun _ => γ) (fun _ => s) w') ((K.k : ℝ≥0) • a) (C.aux_sym_347 s)
      (K.k * (2 * K.aux_sym_5656 60)) 99 2
def AuxNs3586 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ] (Z : σ × K.C → auxDef_263) (z : σ → ℝ) (α γ : σ)
  (a : σ × Fin n → ℝ≥0) (y : A.M.F), AuxNs6477 Z (K.aux_decl_311 z) 0 → (∀ δ, K.aux_sym_10236 ≤ z δ) → Fintype.card σ ≤ K.Q ^ 15 → α ≠ γ →
  AuxNs75.int γ = true → z γ + 2 * K.aux_sym_10236 ≤ z α → K.AuxNs3690 y → K.aux_sym_8586 Z (K.aux_sym_6674 σ) a y (K.aux_sym_5656 60) 100 1 →
  aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → K.S.AuxNs6603 K.μ fun P => ∀ m : ℕ,
    m * Real.log (P.1 : ℕ) + z γ + K.aux_sym_10236 ≤ z α → m * Real.log (P.1 : ℕ) ≤ K.J →
    aux_sym_8306 (X := A.X P.1) Z ((A.aux_sym_68 P.1).aux_sym_344 ((m : ℝ≥0) • y)) (finsetDef_372 (auxDef_2226 α γ (((P.1 : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20)
      (m * K.aux_sym_5656 59)
def AuxNs3774 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {𝒮 𝒜 σ : Type} [Fintype 𝒮] [DecidableEq 𝒮] [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] (Z₀ : 𝒮 → auxDef_263) (Z : 𝒜 → auxDef_263) (z₀ : 𝒮 → ℝ) (z : 𝒜 → ℝ) (I₀ I : Finset aux_sym_247)
  (w : σ → 𝒮 ⊕ 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ), AuxNs6477 (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 →
  Disjoint I₀ I → (∀ s, DependsOn (Z₀ s) (I₀ : Set aux_sym_247)) → (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) →
  (∀ P, AuxNs6901 P fun α => w α ∘ Sum.inr) → K.aux_sym_8586 (Sum.elim Z₀ Z) w a y e i c → 2 * c ≤ K.Q ^ 60 →
  ∃ (h : aux_sym_4202) (Z' : 𝒜 → auxDef_263) (I' : Finset aux_sym_247), AuxNs5301 I₀ h ∧ Disjoint I₀ I' ∧
    (∀ α, DependsOn (Sum.elim Z Z' α) (I' : Set aux_sym_247)) ∧ (∀ P, AuxNs6901 P fun α => auxDef_4083 w α ∘ Sum.inr) ∧
    AuxNs6477 (Sum.elim Z₀ (Sum.elim Z Z')) (Sum.elim z₀ (Sum.elim z z)) 0 ∧
    K.aux_sym_8586 (Sum.elim Z₀ (Sum.elim Z Z')) (auxDef_4083 w) (aux_sym_3343 a a) (y ⊞₂ h • y) (2 * e + 1) i (2 * c + 1) ∧
    aux_sym_1573 K.S (aux_sym_3343 a a) 0 = √2 * aux_sym_1573 K.S a 0
def AuxNs6246 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n), K.AuxNs2514 → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] [AuxNs75 σ]
  (Z : σ × K.C → auxDef_263) (z : σ → ℝ) (I₀ I : Finset aux_sym_247) (a : σ × Fin n → ℝ≥0) (y : A.M.F), AuxNs6477 Z (K.aux_decl_311 z) 0 →
  Fintype.card σ ≤ K.Q ^ 15 → Disjoint I₀ I → (∀ α c, c ≠ ∅ → DependsOn (Z (α, c)) (I₀ : Set aux_sym_247)) →
  (∀ α, DependsOn (Z (α, ∅)) (I : Set aux_sym_247)) → K.aux_sym_8586 Z (K.aux_sym_6674 σ) a y (K.aux_sym_5656 60) 100 1 →
  ∃ (U : ℕ → A.M.F) (h : ℕ → aux_sym_4202), (∀ l, AuxNs5301 I₀ (h l)) ∧ U 0 = y ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧
    ∀ l ≤ K.j₀, K.AuxNs1457 (K.Q ^ 43) (U l) ∧ aux_sym_2804 (U l).aux_sym_2728 ≤ √2 ^ l * aux_sym_1573 K.S a 0 + 2 ^ l * (2 * K.aux_sym_5656 60)

def auxDef_158 : Prop := ∀ {A : AuxStruct6} (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), aux_decl_606 A C → 1 ≤ R → k ≤ R → A.AuxNs1526 x → aux_sym_10033.AuxNs2652 x R → A.AuxNs457 T → (A.aux_sym_68 q).aux_sym_10069 Λ = 0 →
  (A.aux_sym_68 q).aux_sym_10069 p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (aux_sym_2804 x.aux_sym_2728 + δ) →
  Real.log (q : ℕ) * (A.aux_sym_68 q).b x Λ + J * aux_sym_6129 x.aux_sym_2728 x.aux_sym_2728 - δ * J * aux_sym_2804 x.aux_sym_2728 ≤ Real.log (q : ℕ) * (A.aux_sym_68 q).b x p →
  -A.logDef_120 q Λ (x ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ X → A.logDef_120 q Λ x ≤ Y →
  k * A.AuxNs3026 q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + (k : ℝ) ^ 2 / 2 + δ * (2 * aux_sym_2804 x.aux_sym_2728 + k))
def auxDef_855 : Prop := ∀ {A : AuxStruct6} (C J c aux_sym_1384 eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : aux_sym_4202)
  (x x' : A.M.F) (S K : A.M.Sub Unit), aux_decl_606 A C → A.AuxNs457 S → A.AuxNs457 K → (A.aux_sym_68 q).aux_sym_10069 p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → A.AuxNs3026 q p T ≤ J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 + aux_sym_1384) →
  (∀ T, A.AuxNs3026 q Λ T + J * aux_sym_6129 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 x.aux_sym_2728 - eL ≤ A.AuxNs3026 q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  A.B.logDef_89 q S K ≤ J * c * AuxStruct315.rel S K - A.AuxNs3026 q (g • Λ) S - A.AuxNs3026 q Λ K + 4 + 2 * aux_sym_1384 + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
