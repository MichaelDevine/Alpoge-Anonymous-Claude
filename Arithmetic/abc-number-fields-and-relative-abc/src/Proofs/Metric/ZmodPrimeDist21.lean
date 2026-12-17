import Proofs.Metric.ZmodPrimeDistDefs2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

def auxDef_7960 : Prop := ∀ {Γ Δ Θ : Type} {T : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} {E : aux_sym_1797 → Θ},
    Indep T Z → Loc E →
  ∃ g : auxDef_4947, aux_decl_574 g T = T ∧ Indep (aux_sym_352 (aux_decl_574 g E) T) Z

def AuxNs4889 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ}
    {lam η e : ℝ} {Γ Δ : Type}
  (S : AuxNs2966 aux_sym_1473 n lam η) {Z : aux_sym_1797 → Γ} {T : aux_sym_1797 → Δ} {y : S.W.M.F} {r : aux_sym_1473.M.F}, Loc Z → Loc T →
      aux_sym_34 T y →
  (∀ g : auxDef_4947, aux_decl_574 g Z = Z → dist r (S.aux_decl_62 (g • y)) ≤ e) → dist r (S.aux_decl_62 (aux_decl_921 Z y)) ≤ e

def primeDef_141 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} {Z : aux_sym_1797 → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x →
      AuxStruct273 y → aux_sym_34 Z z →
  distDef_23 a x y → AuxNs1023 b y Z f z → AuxNs1023 (2 * a + 2 * b) x Z f z

def AuxNs1983 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l), AuxNs4519 p n l (nnrealDef_214 η l) (aux_sym_11024 η l) t J →
      aux_sym_1256.aux_sym_5591 p η l → j < n →
  1 ≤ ρ → DistNnrealStruct l (nnrealDef_214 η l) (aux_sym_11024 η l) t (auxDef_6216 (L.G j)) (L.G j) (L.q j) ∧
    AuxStruct273 (aux_decl_243 W l fun E => ρ • L.q j E) ∧ Le (aux_decl_243 W l fun E => ρ • L.q j E) fun E =>
            l • L.G (j + 1) E

def AuxNs765 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η' l), AuxNs4519 p n l (nnrealDef_214 η l) (aux_sym_11024 η l) t J →
      aux_sym_1256.aux_sym_5591 p η l →
  aux_sym_1256.aux_sym_5591 p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, DistNnrealStruct l (nnrealDef_214 η l) (aux_sym_11024 η l) t (L.G (j + 1)) (L.G j) q ∧
      Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def AuxNs1999 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    (θ : ℝ≥0)
  {y : aux_sym_6687 W (j + 1)} {y' : aux_sym_6687 W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, nnrealDef_24 θ y y' y₄

def AuxNs4215 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : aux_sym_6687 W (j + 1)} {x' y' : aux_sym_6687 W j}, 7 ≤ p → DistNnrealStruct l θ R t x x' q → Eqv y → Eqv y' →
      nnrealDef_24 θ y y' y₄ →
  0 ≤ t → (∀ E E₂, AuxNs2909 (aux_sym_352 E E₂) → aux_sym_2804 (aux_sym_10645 (zmodNnrealDef_17 θ y y' E E₂)) ≤ π) →
  (distDef_23 d (fun E => l • x E) y → distDef_23 d (fun E => l • x' E) y' →
      distDef_23 (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (distDef_23 d y (fun E => l • x E) → distDef_23 d y' (fun E => l • x' E) →
      distDef_23 (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def AuxNs5809 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {d η η' ν : ℝ}
  {D : AuxNs413 W} (L : AuxNs896 D η l) (L' : AuxNs896 D η' l) {y : aux_sym_6687 W j}, aux_sym_1256.aux_sym_5591 p η l →
      aux_sym_1256.aux_sym_5591 p η' l →
  j * aux_sym_197 η ≤ 1 → j * aux_sym_197 η' ≤ 1 → Eqv y → distDef_23 d (fun E => l • L'.G j E) y →
      (distDef_23 d y fun E => l • L.G j E) →
  (∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (y E)) ≤ ν) → ∀ E, AuxNs2909 E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (aux_sym_197 η - aux_sym_197 η')) + (d + ν) * (4 * l + (d + ν))

def primeNnrealDef_7 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x x' : aux_sym_6687 W j},
  AuxStruct273 x → (Le x fun E => c • aux_sym_9505 W E) → AuxStruct273 x' → ∀ A₁ A₂, AuxNs2909 (aux_sym_352 A₁ A₂) → ∀ s : ℤ,
  pre c x (aux_decl_292 A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) ⊞₂
        (x (aux_decl_292 (aux_sym_5456 p j ∘ A₁) (aux_sym_5456 p j ∘ A₂) s) ⊞₂ x' (aux_sym_5456 p j ∘ A₂))

def primeNnrealDef_6 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {c : ℝ≥0} {x : aux_sym_6687 W j},
  AuxStruct273 x → (Le x fun E => c • aux_sym_9505 W E) →
  AuxStruct273 (pre c x) ∧ Le (pre c x) (fun E => c • aux_sym_9505 W E) ∧ ∀ x', AuxStruct273 x' → Le x x' →
          Le (pre c x) (pre c x')

def primeNnrealDef_4 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {l θ R : ℝ≥0} {t : ℝ}
  {x q : aux_sym_6687 W (j + 1)} {x' : aux_sym_6687 W j}, 7 ≤ p → θ + R = 3 * l → DistNnrealStruct l θ R t x x' q →
  DistNnrealStruct l θ R t (auxDef_6216 x) (auxDef_6216 x') (pre R q)

def primeNnrealDef_3 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {l R ρ : ℝ≥0} {q : aux_sym_6687 W j},
  l ≤ ρ * R → AuxStruct273 q → ∀ E, AuxNs2909 E → aux_decl_243 W l (fun E => ρ • pre R q E) E =
      pre l (aux_decl_243 W l fun E => ρ • q E) E

def zmodPrimeNnrealDef_7 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}
    {l : ℝ≥0} {η : ℝ}
  {D : AuxNs413 W} (L : AuxNs896 D η l) (E : aux_sym_1797 → ZMod (p ^ j)), AuxNs2909 E → aux_decl_293 L j j E = aux_sym_9505 W E

def AuxNs4209 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l), AuxNs4519 p n l (nnrealDef_214 η l) (aux_sym_11024 η l) t J →
      aux_sym_1256.aux_sym_5591 p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, DistNnrealStruct l (nnrealDef_214 η l) (aux_sym_11024 η l) t (aux_decl_293 L (i + 1) (j + 1)) (aux_decl_293 L i j) q ∧
    AuxStruct273 (aux_decl_243 W l fun E => ρ • q E) ∧ Le (aux_decl_243 W l fun E => ρ • q E) fun E =>
            l • aux_decl_293 L i (j + 1) E

def AuxNs2732 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F}, AuxNs86 Z x a j m J → ∃ Y : aux_sym_6687 W j,
      nnrealDef_100 Z x a l Y

def AuxNs1405 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : aux_sym_6687 W j},
      AuxNs4519 p n l θ R t J → j ≤ n →
  AuxNs86 Z x a j m J → nnrealDef_100 Z x a l Y → AuxStruct325 Z x a j m J d → ∀ V : aux_sym_1797 → ℤ, Indep V Z →
      (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ V ω) ≤ J⁻¹ ^ 4 → dist (nnrealDef_212 Z x a l V) (Y E) ≤ d + 1

def AuxNs997 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : aux_sym_6687 W j},
      AuxNs4519 p n l θ R t J → j ≤ n →
  AuxNs86 Z x a j m J → nnrealDef_100 Z x a l Y → AuxStruct325 Z x a j m J d → distDef_23 (d + 1) Y fun E => l • aux_sym_9505 W E

def zmodPrimeNnrealDef_8 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : aux_sym_6687 W j},
      AuxNs4519 p n l θ R t J → j ≤ n →
  AuxNs86 Z x a j m J → nnrealDef_100 Z x a l Y → AuxStruct273 r → (Le r fun E => l • aux_sym_9505 W E) → aux_sym_9554 Z x a r d →
      distDef_23 (d + 1) r Y

def zmodPrimeNnrealDef_9 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j Q : ℕ}
    [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : aux_sym_1797 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : aux_sym_6687 W j},
      AuxNs4519 p n l θ R t J →
  j ≤ n → AuxNs86 Z x a j m J → nnrealDef_100 Z x a l Y → AuxStruct273 q → 1 ≤ ρ →
      (∀ E, AuxNs2909 E → aux_sym_2804 (q E) ≤ 2 * ρ * l * t) →
  AuxStruct273 (aux_decl_243 W l q) → aux_sym_6592 Z x a q m J d → (∀ E, AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (Y E)) ≤ ν) →
  distDef_23 (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (aux_decl_243 W l q)

def zmodPrimeDistDef_5 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : aux_sym_1797 → ZMod Q} {a : W.M.F} {y : aux_sym_6687 W j},
      AuxNs4519 p n l θ R t J → j ≤ n →
  AuxNs86 X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E → aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) →
  AuxStruct325 X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : aux_sym_6687 W j) (c : ℝ), Eqv r → Le r (fun E => l • aux_sym_9505 W E) → distDef_23 c r (fun E => ρ • y E) →
    aux_sym_9554 X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : aux_sym_6687 W j) (b : ℝ), distDef_23 b y q → aux_sym_6592 X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def AuxNs1867 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0} {t J η : ℝ}
  {D : AuxNs413 W} (L : AuxNs896 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : AuxNs423 n q)
  {I : Finset aux_sym_247},
  AuxNs4519 p n l θ R t J → aux_sym_1256.aux_sym_5591 p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
      (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  AuxNs4698 L c I 0 (aux_sym_2232 η l • aux_sym_9505 W fun ω (i : Fin n) => c.X i ω)

def primeFinsetDef_18 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {σ Γ : Type}
    [Fintype σ] [DecidableEq σ]
  {Z : σ → aux_sym_1797 → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, AuxNs2970 Z →
      (∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) → i ∈ s →
  aux_sym_4518 s x = x i ⊞₂ aux_sym_4518 (s.erase i) x

def zmodPrimeNnrealDef_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : AuxNs413 W} (L : AuxNs896 D η l) {c : Fin k → ℤ} {E : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ}
  {y : Fin k → W.M.F},
  aux_sym_1256.aux_sym_5591 p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → AuxNs2909 E → Indep E Z →
      (∀ v, aux_sym_34 Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), aux_sym_5944 p c (fun v => α • (L.G j).up n E ⊞₂ y v) s =
      ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ aux_sym_5944 p c y s

def zmodPrimeDistDef : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n j k : ℕ}
    {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : AuxNs413 W} (L : AuxNs896 D η l) {c : Fin k → ℤ} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {Z : aux_sym_1797 → Δ}
  {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, aux_sym_1256.aux_sym_5591 p η l → j < n → 3 ≤ k →
      (Function.Injective fun i => (c i : ZMod p)) →
  AuxNs2909 (aux_sym_352 E₁ E₂) → Indep (aux_sym_352 E₁ E₂) Z → (∀ v, aux_sym_34 Z (y v)) →
  (∀ s, x s = aux_sym_2232 η l • (L.G (j + 1)).up n (aux_decl_292 E₁ E₂ s) ⊞₂ aux_sym_2232 η l • (L.G j).up n E₂) → ∀ s : ℤ,
  aux_sym_5944 p c (fun v => x (c v) ⊞₂ y v) s = aux_sym_5944 p c (fun v => x (c v)) s ⊞₂ aux_sym_5944 p c y s ∧
    dist (aux_sym_5944 p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2

def aux_decl_979 {N n : ℕ} (E : aux_sym_1797 → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : aux_sym_1797 → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def AuxNs6703 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n k : ℕ}
    {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : AuxNs413 W} (L : AuxNs896 D η l) {c : Fin k → ℤ} {E : aux_sym_1797 → Fin (n + 1) → ZMod (p ^ n)}
  {Z : aux_sym_1797 → Δ}
  {y : Fin k → W.M.F} (i : Fin n), aux_sym_1256.aux_sym_5591 p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → AuxNs2909 E → Indep E Z → (∀ v, aux_sym_34 Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • aux_sym_5944 p c (fun v => aux_sym_1233 L n (aux_decl_979 E i (c v)) ⊞₂ y v) 0)
    (aux_sym_1233 L n (aux_decl_979 E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • aux_sym_5944 p c y 0) ≤ 2 / t

def AuxNs4986 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : AuxNs423 n q)
  {I : Finset aux_sym_247}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : aux_sym_1797 → Fin (n + 1) → ZMod (p ^ n)}, AuxNs4519 p n l θ R t J →
      aux_sym_1256.aux_sym_5591 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) →
      aux_sym_34 (aux_sym_9859 I) u →
  AuxNs4698 L c I δ u → (v : ℝ) ≤ J ^ 40 → AuxNs2909 E → Indep E (aux_sym_9859 I) →
  dist (aux_sym_1233 L n (aux_decl_979 (fun ω a => E ω a + aux_sym_4713 _ (aux_sym_1850 (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (aux_sym_1233 L n (aux_decl_979 E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def AuxNs4020 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n k : ℕ}
    {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : AuxNs423 n q)
  {I : Finset aux_sym_247}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), AuxNs4519 p n l θ R t J → aux_sym_1256.aux_sym_5591 p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 →
      (∀ i ≤ n, c.name i ∈ I) → aux_sym_34 (aux_sym_9859 I) u →
  AuxNs4698 L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) →
      (Function.Injective fun a => (v a : ZMod p)) →
  aux_sym_34 (aux_sym_9859 I) ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    AuxNs4698 L c I (δ + 2) ((k : ℝ≥0)⁻¹ • aux_sym_5944 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def AuxNs4637 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ}
    {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : AuxNs413 W} (L : AuxNs896 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)]
  (c : AuxNs423 n q) {I : Finset aux_sym_247}
  {u : W.M.F}, AuxNs4519 p n l θ R t J → aux_sym_1256.aux_sym_5591 p η l →
      (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → aux_sym_34 (aux_sym_9859 I) u → AuxNs4698 L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J →
      ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ aux_sym_9859 (insert (c.name n) I) = c.X i →
  AuxStruct325 (aux_sym_9859 (insert (c.name n) I)) x ((l / aux_sym_2232 η l) • u) (n - i) m J (4 * n * e) ∧
    aux_sym_9554 (aux_sym_9859 (insert (c.name n) I)) x ((l / aux_sym_2232 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end aux_sym_5167.E.AuxNs6906
