import Proofs.NumberField.NumberFieldMatrixDetDefs3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_4249.aux_sym_1256 (aux_sym_352 aux_sym_9859)
open aux_sym_5167.E (auxDef_263 zmodDef_125)

def AuxNs5301 (I₀ : Finset aux_sym_247) (g : aux_sym_4202) : Prop := aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀

namespace AuxNs218
variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def distFinsetDef_3 (I₀ I : Finset aux_sym_247) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (x : (A.aux_sym_81 P).M.F), Indep E (aux_sym_9859 I) ∧
    (∀ h : aux_sym_4202, AuxNs5301 I₀ h → aux_decl_574 h E = E → h • x = x) ∧
    (∀ g : aux_sym_4202, AuxNs5301 I₀ g → Indep (aux_decl_574 g E) (aux_sym_352 E (aux_sym_9859 I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.auxDef_6224 P y) x ≤ e
def finsetDef_408 (I₀ I : Finset aux_sym_247) (F : 𝒜 → auxDef_263) (g : aux_sym_4202) (p m : ℝ) : Prop :=
  S.AuxNs6603 m fun P => ∃ E : aux_sym_7357 A n P 𝒜, zmodDef_125 ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : aux_sym_1797 → Γ), Indep V (aux_sym_9859 I) ∧
    ∀ h : aux_sym_4202, AuxNs5301 I₀ h → aux_decl_574 h V = V → ∀ α, aux_decl_574 h (aux_decl_574 g (E α)) = aux_decl_574 g (E α)
end AuxNs218

def auxDef_4083 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def finsetDef_430 : Prop := ∀ {Γ : Type} (E : aux_sym_1797 → Γ) (I K K' : Finset aux_sym_247) (g : aux_sym_4202), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset aux_sym_247) : Set aux_sym_247) → aux_sym_1256.AuxNs4454 g K K' → Indep E (aux_sym_9859 I) →
  AuxNs5301 I g ∧ Indep (aux_decl_574 g E) (aux_sym_9859 (I ∪ K))
def zmodFinsetDef_30 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → auxDef_263) (I I' : Finset aux_sym_247)
  (E₀ : σ → aux_sym_1797 → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set aux_sym_247)) → Disjoint I I' → zmodDef_125 q V E₀ p →
  ∃ (E : σ → aux_sym_1797 → ZMod q) (J : Finset aux_sym_247), zmodDef_125 q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set aux_sym_247)
def finsetDef_36 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → auxDef_263)
  (I₀ I : Finset aux_sym_247) (g : aux_sym_4202) (y : A.M.F) (e p m m' : ℝ), S.auxDef_12039 F y e p m → S.finsetDef_408 I₀ I F g p m' →
  S.distFinsetDef_3 I₀ I (g • y) (2 * (aux_sym_2804 y.aux_sym_2728 + e)) e (m + m')
def distFinsetDef : Prop := ∀ {K : Type} [Field K] (W : AuxStruct53 K) {Γ : Type} (E : aux_sym_1797 → Γ) (I₀ : Finset aux_sym_247) (x : W.M.F)
  (δ : ℝ), Indep E (aux_sym_9859 I₀) → (∀ h : aux_sym_4202, AuxNs5301 I₀ h → aux_decl_574 h E = E → h • x = x) →
  (∀ g : aux_sym_4202, AuxNs5301 I₀ g → Indep (aux_decl_574 g E) (aux_sym_352 E (aux_sym_9859 I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : aux_sym_4202, AuxNs5301 I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : aux_sym_4202, AuxNs5301 I₀ g → AuxNs5301 I₀ g' →
    Indep (aux_decl_574 g E) (aux_sym_352 E (aux_sym_9859 I₀)) → Indep (aux_decl_574 g' (aux_sym_352 (aux_decl_574 g E) E)) (aux_sym_352 (aux_sym_352 (aux_decl_574 g E) E) (aux_sym_9859 I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def distFinsetCardDef_2 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (I₀ I : Finset aux_sym_247) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.AuxNs1402 y → S.distFinsetDef_3 I₀ I y δ e m →
  (∃ g : aux_sym_4202, E.AuxNs96.auxDef_12172 I g ∧ S.distFinsetDef_3 I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.aux_sym_79) (m + S.aux_sym_5341)) ∧
  (m + S.aux_sym_5341 < S.card → ∀ h : aux_sym_4202, AuxNs5301 I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.aux_sym_79)
def AuxNs6710 : Prop := ∀ {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) (I₀ I : Finset aux_sym_247) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → aux_sym_4202) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, AuxNs5301 I₀ (h l)) → S.AuxNs215 I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.AuxNs12 ρ D y → 2 ^ j * ρ ≤ S.aux_sym_4644 → 2 ^ j * (D + S.aux_sym_9945) ≤ S.aux_sym_9049 →
  S.distFinsetDef_3 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.aux_sym_5341 < S.card →
  Φ y ≤ (a₀ + j * a') * aux_sym_2804 y.aux_sym_2728 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.aux_sym_79)) + μ

def auxDef_14067 : Prop := auxDef_9707 → finsetDef_36
def auxDef_5961 : Prop := finsetDef_430 → distFinsetDef
def auxDef_7745 : Prop := auxDef_9707 → AuxNs228 → finsetDef_430 → distFinsetDef → distFinsetCardDef_2
def auxDef_7643 : Prop := AuxNs228 → distFinsetCardDef_2 → AuxNs6710

end aux_sym_5167.aux_sym_10058.AuxNs4887
