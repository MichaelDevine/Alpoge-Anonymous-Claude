import Proofs.Metric.ZmodDistNnreal5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

def finsetDef_146 (I : Finset aux_sym_247) (g : aux_sym_4202) : Prop := ∃ K : Finset aux_sym_247, Disjoint I K ∧ Renaming g.1 K

def distFinsetDef_4 (S : AuxNs2854 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m : ℝ) : Prop :=
  S.AuxNs6862 m fun P => ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (w : (A.res P).M.F), Indep E (aux_sym_1256.aux_sym_9859 I) ∧
    (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e

def auxDef_12039 (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → auxDef_3536) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.AuxNs6862 m fun P => ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e

def zmodFinsetDef_7 (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset aux_sym_247)
    (F : σ → auxDef_3536) (g : aux_sym_4202) (p m : ℝ) : Prop :=
  S.AuxNs6862 m fun P => ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2068 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => aux_decl_574 g⁻¹ (E α) ω) (aux_sym_1256.aux_sym_9859 I)

structure AuxNs1676 (S : AuxNs2854 d n) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.AuxNs4488 y → S.AuxNs4488 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : aux_sym_4202) (y : A.M.F), finsetDef_146 I g → S.AuxNs4488 y → Φ y - a' * aux_sym_2804 y.aux_sym_2728 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.AuxNs4488 y → Φ y ≤ a * aux_sym_2804 y.aux_sym_2728

def finsetDef_47 : Prop :=
  ∀ {Γ : Type} (E : aux_sym_1797 → Γ) (I K K' : Finset aux_sym_247) (g : aux_sym_4202), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset aux_sym_247) : Set aux_sym_247) → aux_sym_1256.AuxNs4454 g K K' →
      Indep E (aux_sym_1256.aux_sym_9859 I) →
    Indep (aux_decl_574 g E) E ∧ Indep (aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E) (aux_sym_1256.aux_sym_9859 I)

def distDef_22 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction aux_sym_4202 X] [IsIsometricSMul aux_sym_4202 X] {Γ : Type} (E : aux_sym_1797 → Γ)
    (w : X) (g g' : aux_sym_4202), (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) → Indep (aux_decl_574 g E) E →
    Indep (aux_decl_574 g' E) E → dist w (g • w) = dist w (g' • w)

def distFinsetDef_7 : Prop :=
  ∀ {A : aux_sym_279} (y : A.M.F), A.AuxNs1526 y → ∀ N : Finset aux_sym_247, ∃ (g : aux_sym_4202)
    (N' : Finset aux_sym_247), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * aux_sym_2804 y.aux_sym_2728 ^ 2 ∧
    ∀ {Γ : Type} (E : aux_sym_1797 → Γ), DependsOn E (N : Set aux_sym_247) → DependsOn (aux_decl_574 g E) (N' : Set aux_sym_247)

def sqrtFinsetCardDef : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m : ℝ),
    S.AuxNs4488 y → distFinsetDef_4 S I y e m → 0 ≤ e → m + 2 * S.auxDef_1307 < S.aux_sym_5528.card →
    ∃ g : aux_sym_4202, finsetDef_146 I g ∧ aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 + (4 * e +
        S.auxDef_9810) ∧
      distFinsetDef_4 S I (y ⊞₂ g • y) (2 * e + S.auxDef_9810) (m + S.auxDef_1307)

def auxDef_5060 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (I : Finset aux_sym_247) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    AuxNs1676 S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.auxDef_1307 → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.aux_sym_1745 →
      2 ^ j * (D + 2 * S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) ≤ S.aux_sym_8016 → distFinsetDef_4 S I y
          e m → 0 ≤ e →
      m + 2 * j * S.auxDef_1307 < S.aux_sym_5528.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * aux_sym_2804 y.aux_sym_2728 + 4 * j * (a + 2 * a') * (e +
          S.auxDef_9810) + μ

def finsetDef_383 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (I : Finset aux_sym_247) (y : A.M.F) (e m e' m'
      : ℝ),
    distFinsetDef_4 S I y e m → e ≤ e' → m ≤ m' → distFinsetDef_4 S I y e' m'

def zmodFinsetDef_30 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → auxDef_3536) (I I' : Finset
      aux_sym_247)
    (E₀ : σ → aux_sym_1797 → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set aux_sym_247)) → Disjoint I I' →
    AuxNs2068 q V E₀ p →
      ∃ E : σ → aux_sym_1797 → ZMod q, AuxNs2068 q V E p ∧ Indep (fun ω α => E α ω) (aux_sym_1256.aux_sym_9859 I)

def finsetDef_143 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset aux_sym_247) (F : σ → auxDef_3536) (g : aux_sym_4202) (y : A.M.F) (e p m m' : ℝ), auxDef_12039 S F y e p m
        →
    zmodFinsetDef_7 S I F g p m' → distFinsetDef_4 S I (g⁻¹ • y) e (m + m')

def zmodDef_220 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → auxDef_3536) (Z : τ → auxDef_3536) (w :
        AuxNs6801.zmodDef_201 A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    AuxNs6801.AuxNs1308 S Z w y e p m → AuxNs6801.auxDef_9306 S w → S.AuxNs6862 m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    auxDef_12039 S F y e p (m + m')

def auxDef_8458 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → auxDef_3536) (y y' : A.M.F) (e e' p m m' : ℝ), auxDef_12039 S F y e p m → auxDef_12039 S F y' e' p
        m' →
    S.AuxNs4488 y → S.AuxNs4488 y' → auxDef_12039 S F (y ⊞₂ y') (e + e' + S.auxDef_9810) p (m + m' +
        S.auxDef_1307)

def nnrealDef_98 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → auxDef_3536) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), auxDef_12039 S F y e p m →
    auxDef_12039 S F (ξ • y) (ξ * e) p m

def distDef_6 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → auxDef_3536) (y y' : A.M.F) (e e' p m : ℝ), auxDef_12039 S F y e p m → dist y' y ≤ e' →
    auxDef_12039 S F y' (e + e') p m

def auxDef_7800 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → auxDef_3536) (y : A.M.F) (e p m e' p' m' : ℝ), auxDef_12039 S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    auxDef_12039 S F y e' p' m'

def auxDef_3893 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → auxDef_3536) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : aux_sym_4249.aux_sym_6440.AuxNs1460 φ), LipschitzWith 1
        φ →
    auxDef_12039 S F y e p m → auxDef_12039 S F (aux_sym_4249.aux_sym_6440.comp φ hφ y) e p m

def auxDef_2139 : Prop :=
  finsetDef_47 ∧ distDef_22 ∧ distFinsetDef_7 ∧ sqrtFinsetCardDef ∧ auxDef_5060 ∧ finsetDef_383 ∧
    zmodFinsetDef_30 ∧ finsetDef_143 ∧ zmodDef_220 ∧ auxDef_8458 ∧ nnrealDef_98 ∧ distDef_6 ∧
    auxDef_7800 ∧ auxDef_3893

end aux_sym_4781.AuxNs114
