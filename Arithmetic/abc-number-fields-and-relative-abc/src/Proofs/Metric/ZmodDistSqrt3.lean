import Proofs.Metric.ZmodDistNnreal9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96

def finsetDef_385 : Prop :=
  ∀ {Γ : Type} (E : aux_sym_1797 → Γ) (I K K' : Finset aux_sym_247) (g : aux_sym_4202), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset aux_sym_247) : Set aux_sym_247) → aux_sym_1256.AuxNs4454 g K K' →
        Indep E (aux_sym_1256.aux_sym_9859 I) →
    Indep (aux_decl_574 g E) E ∧ Indep (aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E) (aux_sym_1256.aux_sym_9859 I)

def distDef_14 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction aux_sym_4202 X] [IsIsometricSMul aux_sym_4202 X] {Γ : Type} (E : aux_sym_1797 → Γ)
      (w : X) (g g' : aux_sym_4202),
    (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) → Indep (aux_decl_574 g E) E → Indep (aux_decl_574 g' E) E → dist w (g • w) =
        dist w (g' • w)

def distFinsetDef_5 : Prop :=
  ∀ {A : aux_sym_279} (y : A.M.F), A.AuxNs1526 y → ∀ N : Finset aux_sym_247, ∃ (g : aux_sym_4202) (N' : Finset aux_sym_247),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * aux_sym_2804 y.aux_sym_2728 ^ 2 ∧
    ∀ {Γ : Type} (E : aux_sym_1797 → Γ), DependsOn E (N : Set aux_sym_247) → DependsOn (aux_decl_574 g E) (N' : Set aux_sym_247)

def finsetCardDef_14 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m : ℝ),
    S.AuxNs1402 y → auxDef_200 S I y e m → 0 ≤ e → m + 2 * S.aux_sym_5341 < S.W.card →
    ∃ g : aux_sym_4202, auxDef_12172 I g ∧ aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 + (4 * e + S.aux_sym_79) ∧
      auxDef_200 S I (y ⊞₂ g • y) (2 * e + S.aux_sym_79) (m + S.aux_sym_5341)

def AuxNs6281 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    AuxNs215 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.aux_sym_5341 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.aux_sym_4644 →
      2 ^ j * (D + 2 * S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) ≤ S.aux_sym_9049 → auxDef_200 S I y e m → 0 ≤ e →
          m + 2 * j * S.aux_sym_5341 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * aux_sym_2804 y.aux_sym_2728 + 4 * j * (a + 2 * a') * (e + S.aux_sym_79) + μ

def finsetDef_44 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m e' m' : ℝ),
    auxDef_200 S I y e m → e ≤ e' → m ≤ m' → auxDef_200 S I y e' m'

def zmodFinsetDef_26 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → auxDef_263) (I I' : Finset aux_sym_247)
      (E₀ : σ → aux_sym_1797 → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set aux_sym_247)) → Disjoint I I' → zmodDef_125 q V E₀ p →
    ∃ E : σ → aux_sym_1797 → ZMod q, zmodDef_125 q V E p ∧ Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_9859 I)

def finsetDef_180 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset aux_sym_247) (F : σ → auxDef_263)
    (g : aux_sym_4202) (y : A.M.F) (e p m m' : ℝ), auxDef_12039 S F y e p m → aux_sym_311 S I F g p m' →
        auxDef_200 S I (g⁻¹ • y) e (m + m')

def zmodDef_131 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → auxDef_263) (Z : τ → auxDef_263) (w : auxDef_2943 A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    distDef_20 S Z w y e p m → auxDef_12249 S w →
    S.AuxNs6603 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    auxDef_12039 S F y e p (m + m')

def auxDef_13490 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → auxDef_263) (y y' : A.M.F)
    (e e' p m m' : ℝ), auxDef_12039 S F y e p m → auxDef_12039 S F y' e' p m' → S.AuxNs1402 y → S.AuxNs1402 y' →
    auxDef_12039 S F (y ⊞₂ y') (e + e' + S.aux_sym_79) p (m + m' + S.aux_sym_5341)

def nnrealDef_98 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → auxDef_263) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), auxDef_12039 S F y e p m → auxDef_12039 S F (ξ • y) (ξ * e) p m

def distDef_6 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → auxDef_263) (y y' : A.M.F)
    (e e' p m : ℝ), auxDef_12039 S F y e p m → dist y' y ≤ e' → auxDef_12039 S F y' (e + e') p m

def auxDef_7800 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → auxDef_263) (y : A.M.F)
    (e p m e' p' m' : ℝ), auxDef_12039 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → auxDef_12039 S F y e' p' m'

def auxDef_3893 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → auxDef_263) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : aux_sym_4249.aux_sym_6440.AuxNs1460 φ), LipschitzWith 1 φ →
    auxDef_12039 S F y e p m → auxDef_12039 S F (aux_sym_4249.aux_sym_6440.comp φ hφ y) e p m

def auxDef_11415 : Prop :=
  finsetDef_385 ∧ distDef_14 ∧ distFinsetDef_5 ∧ finsetCardDef_14 ∧ AuxNs6281 ∧ finsetDef_44 ∧
  zmodFinsetDef_26 ∧ finsetDef_180 ∧ zmodDef_131 ∧ auxDef_13490 ∧ nnrealDef_98 ∧ distDef_6 ∧ auxDef_7800 ∧
      auxDef_3893

end aux_sym_5167.E.AuxNs96
