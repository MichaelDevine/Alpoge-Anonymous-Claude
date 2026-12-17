import Proofs.NumberField.NumberFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576 aux_sym_2332)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297)
open aux_sym_2639 (aux_sym_6077 aux_sym_96 auxDef_8316 AuxNs5727 auxDef_150 AuxNs6506 AuxNs3073 submoduleLogCardDef AuxNs3832 auxDef_11668)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816 aux_sym_1372)

def aux_sym_7591 {D : AuxStruct54} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → aux_sym_5046 D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* aux_sym_9710 D.n l) : Prop :=
  ∀ g, ϱ g ∈ aux_sym_5953 D.L l ∧ ∀ N : ℕ, 0 < N → aux_sym_8736 (aux_sym_10744 l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - aux_sym_7081 _ (ρ g N))
def AuxNs5132 : Prop := ∀ (D : AuxStruct54) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l), aux_sym_96 D ρ → ∃ ϱ : Γ →* aux_sym_9710 D.n l, aux_sym_7591 ρ ϱ ∧
  ∀ g, aux_sym_3824 v (ϱ g) ∈ aux_sym_10459 D.L v.toVal 1 ∧ ∀ U, (auxDef_8316 U (ρ g) → ∀ a ∈ aux_sym_13 U, aux_sym_3824 v (ϱ g) ∈ aux_decl_371 a) ∧
    (AuxNs339 (ρ g) U U → ∀ a ∈ aux_sym_13 U, (aux_sym_3824 v (ϱ g)).1 *ᵥ a ∈ aux_sym_13 U) ∧ ∀ (D' : AuxStruct54) ρ' (h_step_25787 : Γ →* aux_sym_9710 D'.n l) β, aux_sym_7591 ρ' h_step_25787 →
      aux_sym_2902.matrixDef_261 (ρ g) (ρ' g) U β β → ∀ a ∈ aux_sym_13 U, (aux_sym_3824 v (h_step_25787 g)).1 *ᵥ aux_sym_9701 β *ᵥ a = aux_sym_9701 β *ᵥ (aux_sym_3824 v (ϱ g)).1 *ᵥ a
def AuxNs181 {D D' : AuxStruct54} (i : AuxStruct101 D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → aux_sym_5046 D.n ℤ) (ρ' : Γ → ℕ → aux_sym_5046 D'.n ℤ) : Prop := aux_sym_96 D ρ ∧
  ((∀ g, auxDef_8316 i.𝔱 (ρ g)) ∨ (∀ g, auxDef_8316 i.h_step_6848 (ρ g)) ∨ (aux_sym_96 D' ρ' ∧
    ∀ g, AuxNs339 (ρ g) i.U i.U ∧ auxDef_8316 (aux_sym_6077 D i.U i.t) (ρ g) ∧ aux_sym_2902.matrixDef_261 (ρ g) (ρ' g) i.U i.β i.β))
def AuxNs49 {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} {s : AuxNs2662 i c q} (τ : aux_sym_5232 s) (l : aux_sym_7730) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ aux_decl_411 (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ aux_sym_13 (aux_sym_6077 D i.U i.t), aux_decl_371 a) ⊓ aux_sym_7328 D.L (τ.v l).toVal τ.h (τ.r l)
def comapDef_14 : Prop := auxDef_2564 fun C D _ i _ _ s => ∀ τ : aux_sym_5232 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* aux_sym_9710 D.n l), AuxNs181 i ρ ρ' →
  aux_sym_7591 ρ ϱ → let Γ₁ := (AuxNs49 τ l).comap ((aux_sym_3824 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def auxDef_12615 : Prop := auxDef_3007 fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ aux_sym_10459 D.L (aux_sym_10744 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  aux_sym_3824 (τ.v l) k ∈ AuxNs49 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def subgroupZmodFinsetDef : Prop := ∀ C₃ : ℕ, auxDef_3007 fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.aux_sym_4990 →
    (∀ q ∈ κ.g.aux_sym_4990, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map aux_sym_9587) → AuxNs3073 κ.g.Γ κ.M (κ.b.aux_sym_79 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, aux_sym_96 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* aux_sym_9710 D.n l, aux_sym_7591 ρ ϱ →
      let Γ₁ := (AuxNs49 τ l).comap ((aux_sym_3824 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def logFinsetCardDef_14 : Prop := auxDef_9744 fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (aux_sym_5566 D₁.n)) (X : ℝ), D₁.n ≤ n → AuxNs5727 D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ aux_sym_10647 M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → submoduleLogCardDef Γ M (b.aux_sym_79 R) n X

def aux_decl_381 (D : AuxStruct54) (x : aux_sym_3583 D.n ℝ) (g : aux_sym_5566 D.n) : ℝ := (aux_sym_2332 D.L x * aux_sym_1372 g⁻¹.1 * aux_sym_2332 D.L x * aux_sym_1372 g.1).trace
def auxDef_7544 : Prop := ∀ (D : AuxStruct54) (g : aux_sym_5566 D.n) (π π₀ θ : aux_sym_5046 D.n ℂ), ∀ x ∈ D.X, aux_sym_10576 D.L g.1 → θ = (aux_sym_2332 D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * aux_sym_9701 g.1 * π₀ * aux_sym_9701 g⁻¹.1).trace; ‖ξ‖ ≤ aux_decl_381 D x g ∧ (ξ = 0 → π * aux_sym_9701 g.1 * π₀ = 0)
def auxDef_4130 : Prop := ∀ n, ∃ c : ℕ, ∀ D : AuxStruct54, D.n ≤ n → ∀ y ∈ D.X, ∀ g : aux_sym_5566 D.n, D.Hom D g.1 →
  (aux_sym_8639 D y (aux_sym_816 g.1 y - y) ≤ 1 → ∀ j ≤ n, aux_decl_381 D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.aux_sym_5807 3).map aux_sym_9587 →
    (Z + (aux_sym_9261 D.L ℤ).det.natAbs + 2) ^ c * aux_sym_8639 D y (aux_sym_816 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (aux_sym_7755 a)) ∧
      ad D.L ℚ (aux_sym_7755 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
def AuxNs6178.x' : aux_sym_3583 κ.D₁.n ℝ := aux_sym_816 (aux_sym_7081 ℚ κ.b.ι) i.x'
def AuxNs6178.aux_sym_1065 (q₂ : ℕ) (a : aux_sym_5566 κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : aux_sym_7730, (l ∉ τ.𝓛 → aux_sym_5701 (aux_sym_10744 l) ‖(q₂ : ℚ_[l])‖⁻¹ (aux_sym_8265 l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * aux_sym_8265 l a ∈ κ.g.K' l)
def AuxNs6178.aux_sym_6463 (A : aux_sym_5046 κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ aux_sym_13 i.h_step_6848,
  (s.R'.π j * κ.b.J' * aux_sym_9701 A * κ.b.J) *ᵥ a = 0
end
def traceRingHomComplexDef : Prop := auxDef_3007 fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * aux_sym_9701 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      aux_sym_9701 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ) → ξ ≤ 1 ∧
      (aux_sym_9214 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def aux_sym_8085 : Prop := auxDef_3007 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' →
  aux_decl_381 κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.aux_sym_6463 (a * a'⁻¹).1
def aux_sym_7659 : Prop := auxDef_3007 fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, aux_sym_10647 N d.1 ∧ κ.aux_sym_6463 d.1 ∧ A = aux_sym_9701 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def aux_sym_3096 : Prop := auxDef_3007 fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.aux_sym_1065 q₂ a → y' = a.1 *ᵥ aux_sym_7755 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.aux_sym_6463 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') < 1 → y = 0
def auxDef_11956 : Prop := auxDef_3007 fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.AuxNs163 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  AuxNs6506 κ.g.Γ κ.M (κ.b.aux_sym_79 R) i.p i.p' E Z r i.x'
def auxDef_2713 : Prop := ∀ S, aux_sym_10278.complexLogFinsetDef_2 S → aux_sym_10523 → auxDef_773 → finrankDef_49 → auxDef_7153 → complexProdDef_20 → logFinsetCardDef_14 → comapDef_14 → subgroupZmodFinsetDef → auxDef_11956 → cardDef_110 → auxDef_11668
end aux_sym_6671.aux_sym_6929
