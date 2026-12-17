import Proofs.General.LogNnrealDefs

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96

def expDef_33 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    AuxNs6477 Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y ρ →
    Nonempty (aux_sym_2482 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def auxDef_12344 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, aux_sym_5955 (aux_decl_3 Z) (aux_decl_3 (aux_sym_6009 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y ρ → Nonempty (aux_sym_2482 Z α γ y ρ k N H π')

def expFinsetDef : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (α γ : σ) (I I' : Finset aux_sym_247) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → AuxNs1531 (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set aux_sym_247)) →
    aux_sym_297 (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → aux_sym_5955 (aux_decl_3 Z) (aux_decl_3 (aux_sym_6009 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def auxDef_11220 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.AuxNs149 s → F.E.aux_sym_10349 (aux_sym_154 s)

def AuxNs1387 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (s : ℤ × ℤ),
    A.AuxNs1526 y → F.AuxNs149 s → A.AuxNs1526 (F.aux_sym_347 s) ∧ aux_sym_10033.AuxNs2652 (F.aux_sym_347 s) (k * ρ) ∧ (F.aux_sym_347 s).aux_sym_181 = k * y.aux_sym_181 ∧
      d.D (F.aux_sym_347 s) ≤ F.aux_decl_350 S + (k * ρ : ℝ) ^ 2 * ht s

def auxDef_9424 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.AuxNs149 s → F.AuxNs149 s' → aux_sym_2804 (F.aux_sym_347 s).aux_sym_2728 = aux_sym_2804 (F.aux_sym_347 s').aux_sym_2728

def AuxNs2052 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.AuxNs1526 y → AuxNs5071 S Z a y e p m →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.AuxNs149 s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := aux_sym_127 n S.κ (fun j => a (α, j)) - aux_sym_127 n S.κ (fun j => a (γ, j)) + S.fld_1686 k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.aux_decl_350 S / S.η + 2 * (k + 1) * T
    AuxNs5071 S (aux_sym_6009 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.aux_sym_347 s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', AuxStruct302 S Z (p - π') m'' → m' + m'' < S.W.card →
        k * aux_sym_1573 S a 0 ^ 2 - μ - δ * aux_sym_1573 S a 0 ≤ aux_sym_2804 (F.aux_sym_347 s).aux_sym_2728 * aux_sym_1573 S a 0 ∧ aux_sym_2804 (F.aux_sym_347 s).aux_sym_2728 ≤ k * aux_sym_1573 S a 0 + δ

def AuxNs5300 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    ZmodDistNnrealStruct ζ κ κ₁ l → aux_sym_2011 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → AuxNs2909 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (aux_decl_254 (K := AlgebraicClosure (ZMod p)) p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (algHomZmodDef_7 ((s₁ : ZMod p) / s₂))) ≤ b →
    let aux_sym_991 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := aux_sym_2804 (ζ E a)
    let δ := k * e₀ + b
    let μ := aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ aux_sym_6129 x (ζ aux_sym_991 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ aux_sym_991 a) ≤ δ / k + √(2 * μ / k) ∧
      aux_sym_2804 x ≤ k * r + δ

def AuxNs3238 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (s : ℤ × ℤ) (T : ℝ),
    F.AuxNs149 s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.AuxNs6603 (4 * (k * ρ) * F.aux_decl_350 S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.auxDef_6224 P (F.aux_sym_347 s)) (aux_decl_254 (K := AlgebraicClosure (ZMod P)) P (fun v => algHomZmodDef_7 (N v : ZMod P))
        (fun v => A.auxDef_6224 P (F.E.z v)) (algHomZmodDef_7 ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def AuxNs3206 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n),
    A.AuxNs1526 y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.aux_decl_350 S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).aux_sym_344 (m • (k : ℝ≥0)⁻¹ • F.aux_sym_347 (0, 1))) ((A.pl ℓ).aux_sym_344 (m • (k : ℝ≥0)⁻¹ • F.aux_sym_347 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (aux_sym_2804 (F.aux_sym_347 (0, 1)).aux_sym_2728 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def nnrealDef_213 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → aux_sym_437 a a' →
    0 ≤ aux_sym_127 n κ a - aux_sym_127 n κ a' ∧ aux_sym_127 n κ a - aux_sym_127 n κ a' ≤ n * κ

def auxDef_8615 : Prop := AuxNs5300 ∧ AuxNs3238 ∧ auxDef_12344 ∧ expFinsetDef ∧ expDef_33 ∧ auxDef_11220 ∧ AuxNs1387 ∧ auxDef_9424 ∧ AuxNs2052 ∧ AuxNs3206 ∧ nnrealDef_213

def nnrealSumDef_7 : Prop :=
  ∀ {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    aux_sym_25 S b J t → aux_sym_6058 n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.AuxNs1526 y → AuxNs5071 S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.AuxNs149 s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.aux_decl_350 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.aux_sym_347 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      AuxNs5071 S (aux_sym_6009 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.aux_sym_347 s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def auxDef_11036 : Prop := AuxNs5300 ∧ AuxNs3238 ∧ expDef_33 ∧ auxDef_11220 ∧ AuxNs1387 ∧ auxDef_9424 ∧ AuxNs2052 ∧ AuxNs3206 ∧ nnrealDef_213

def auxDef_7553 : Prop := nnrealSumDef_7

end aux_sym_5167.E.AuxNs430
