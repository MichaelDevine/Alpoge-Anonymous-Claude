module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2
public import Proofs.Integration.IntegralNumberFieldPlace3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261
open Finset Real NumberField IsDedekindDomain Module aux_sym_5167.V.aux_sym_7037 Height
open scoped Pointwise Classical

def logDef_2 : Prop := ∀ {Ω α β γ : Type} (μ : aux_sym_4778 Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.sumDef_69 →
  0 ≤ μ.auxDef_13926 X Y ∧ μ.auxDef_13926 X Y ≤ μ.aux_sym_6188 X ∧ μ.aux_sym_6188 X ≤ Real.log #(μ.supp.image X) ∧
  (μ.auxDef_4843 Z Y → μ.auxDef_13926 X Z ≤ μ.auxDef_13926 X Y) ∧ (μ.auxDef_4843 Y X → μ.auxDef_13926 X Y = 0) ∧
  μ.auxDef_13926 (fun ω => (X ω, Z ω)) Y = μ.auxDef_13926 Z Y + μ.auxDef_13926 X (fun ω => (Y ω, Z ω))

def auxDef_9440 (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.sumDef_69 → μ₂.sumDef_69 →
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.aux_decl_100 μ₂).aux_decl_2 W).aux_sym_10912 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => x ω.1) W ≤ ε * (μ₁.auxDef_13926 x al + μ₂.auxDef_13926 y be)

def auxDef_2827 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ auxDef_9440 ε κ

def expDef_5 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : aux_sym_4778 Ω₁)
  (μ₂ : aux_sym_4778 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.sumDef_69 → μ₂.sumDef_69 →
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.auxDef_13926 x al + μ₂.auxDef_13926 y be < Real.exp (-21 / ε) →
  (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => x ω.1) W ≤ ε * (μ₁.auxDef_13926 x al + μ₂.auxDef_13926 y be)

def logSqrtDef_5 : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : aux_sym_4778 Ω₁)
  (μ₂ : aux_sym_4778 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.sumDef_69 → μ₂.sumDef_69 →
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.aux_decl_100 μ₂).aux_decl_2 W).aux_sym_10912 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.auxDef_13926 x al + μ₂.auxDef_13926 y be)

def auxDef_13289 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.sumDef_69 → μ₂.sumDef_69 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.aux_sym_10912 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.aux_sym_10912 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.aux_sym_10912 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.aux_sym_10912 fun ω => mu ω = l) →
  (μ₁.aux_decl_100 μ₂).auxDef_4843 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.auxDef_13926 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.auxDef_13926 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.aux_decl_100 μ₂).auxDef_13926 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.aux_decl_100 μ₂).aux_sym_10912 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.aux_decl_100 μ₂).aux_decl_2 W).aux_sym_10912 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.sumDef_7 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_7 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def expDef_30 : Prop := ∀ {Ω α β : Type} (μ : aux_sym_4778 Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.sumDef_69 →
  0 < γ → μ.auxDef_13926 T V ≤ K → γ ≤ μ.aux_sym_10912 E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.aux_sym_10912 fun ω => E ω ∧ T ω = τ (V ω)

def auxDef_6415 : Prop := logDef_2 → expDef_5
def auxDef_5788 : Prop := logDef_2 → logSqrtDef_5
def auxDef_5018 : Prop := expDef_5 → logSqrtDef_5 → auxDef_2827
def auxDef_4067 : Prop := logDef_2 → auxDef_13289
def auxDef_1916 : Prop := logDef_2 → expDef_30

def complexNormFinsetDef_9 (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def complexNormLogDef : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((complexNormFinsetDef_9 X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((complexNormFinsetDef_9 X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (complexNormFinsetDef_9 X₂ ν₂ θ (a * c)) (complexNormFinsetDef_9 X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def auxDef_10779 : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => Quotient.mk (aux_decl_198 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def auxDef_9083 : Prop := logDef_2 → complexNormLogDef → auxDef_10779

namespace AuxNs343
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def aux_decl_134 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (h_step_48375 : Setoid K) : AuxNs343 K := ⟨A, n₀, ⊤, h_step_48375, Setoid.comap Prod.snd h_step_48375⟩

def auxDef_14190 (σ : AuxNs343 K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', aux_sym_269 P σ.n a = aux_sym_269 P σ.n a' → a = a'

def auxDef_5778 (σ : AuxNs343 K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.aux_sym_10513 C ω.1 ω.2.2 < R₀)

end AuxNs343

def numberFieldLogFinsetDef_2 : Prop := logDef_2 → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : AuxNs343 K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.AuxNs91 P A C →
  ∃ L : Finset (AuxNs343 K), (∀ τ ∈ L, τ.AuxNs91 P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.auxDef_8551 P A B C ε κ R₀ ∨ τ.auxDef_14190 P ∨ τ.auxDef_5778 B C R₀)) ∧
    (L : Set (AuxNs343 K)).PairwiseDisjoint AuxNs343.A' ∧ L.biUnion AuxNs343.A' = σ₀.A' ∧
    σ₀.aux_sym_7170 P B C - ε * σ₀.aux_sym_3103 P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.aux_sym_7170 P B C

def AuxNs20 : Prop := logDef_2 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (h_step_48375 : Setoid K) (L : Finset (AuxNs343 K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => Quotient.mk h_step_48375 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, aux_sym_269 P n₀ a = aux_sym_269 P n₀ a') →
  (∀ τ ∈ L, τ.AuxNs91 P A C ∧ τ.mu ≤ h_step_48375 ∧ (τ.auxDef_14190 P ∨ τ.auxDef_5778 B C R₀)) →
  (L : Set (AuxNs343 K)).PairwiseDisjoint AuxNs343.A' → L.biUnion AuxNs343.A' = A →
  (AuxNs343.aux_decl_134 A n₀ h_step_48375).aux_sym_7170 P B C - η / 70 * (AuxNs343.aux_decl_134 A n₀ h_step_48375).aux_sym_3103 P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.aux_sym_7170 P B C → False

def numberFieldLogFinsetDef : Prop := logDef_2 → numberFieldLogFinsetDef_2 → AuxNs20 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (h_step_48375 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).auxDef_13926 (fun ω => Quotient.mk h_step_48375 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : AuxNs343 K, σ.mu ≤ h_step_48375 ∧ σ.auxDef_8551 P A B C (η / 70) κ R₀

namespace AuxNs343
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : AuxNs343 K)

def finsetDef_9 : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → aux_sym_61 q a = aux_sym_61 q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → aux_sym_61 q c = aux_sym_61 q c')

def aux_sym_4220 (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def auxDef_8833 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.aux_decl_3 B C).sumDef_7 (fun ω => |(aux_sym_61 q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.aux_decl_3 B C).aux_decl_2 σ.aux_sym_4220).aux_sym_10912 fun p => (Δ : ℤ) ≤ |aux_sym_61 q p.1.2.2 - aux_sym_61 q p.2.2.2|

def auxDef_1209 (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.aux_decl_3 B C).aux_decl_2 σ.aux_sym_4220).aux_sym_10912 fun p => R₀ ≤ σ.aux_sym_10513 C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * aux_sym_61 q (p.2.2.2 / p.1.2.2 - 1))

end AuxNs343

def numberFieldFinsetDef_12 : Prop := logDef_2 → auxDef_13289 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0) → σ.auxDef_8551 P A B C ε κ R₀ →
    ∀ q ∈ σ.finsetDef_9 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.auxDef_8833 B C q Δ m K₁ κ₁

def AuxNs5193 : Prop := logDef_2 → expDef_30 → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → auxDef_9440 ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0) → σ.auxDef_8551 P A B C ε κ R₀ →
    ∀ q ∈ σ.finsetDef_9 P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.auxDef_8833 B C q Δ m K₁ κ₁ → κ₃ ≤ σ.auxDef_1209 B C q Δ R₀

def numberFieldFinsetDef_3 : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0) → σ.mu ≤ aux_decl_198 K →
  σ.auxDef_8551 P A B C ε κ R₀ →
  (∀ q ∈ σ.finsetDef_9 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.auxDef_8833 B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.auxDef_1209 B C q Δ R₀) →
  AuxNs253 K κ₃ K₁ R₀

def numberFieldFinsetDef_9 : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  auxDef_9440 ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : AuxNs343 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, aux_sym_61 q x = 0) → σ.mu ≤ aux_decl_198 K →
    σ.auxDef_8551 P A B C ε κ R₀ → AuxNs253 K κ₃ K₁ R₀

def auxDef_2485 : Prop := logDef_2 → auxDef_13289 → expDef_30 → numberFieldFinsetDef_12 → AuxNs5193 → numberFieldFinsetDef_3 → numberFieldFinsetDef_9

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → AuxNs253 K κ K₁ R₀

def auxDef_3559 : Prop := logDef_2 → auxDef_2827 → auxDef_13289 → expDef_30 → auxDef_10779 → numberFieldLogFinsetDef → numberFieldLogFinsetDef_2 → AuxNs20 → numberFieldFinsetDef_9 →
  Core

def numberFieldFinrankLogDef_24 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, aux_sym_61 q c = aux_sym_61 q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    aux_decl_372 (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(aux_sym_61 q c' : ℝ) - aux_sym_61 q c| * aux_sym_4393 q) / finrank ℚ K

def numberFieldDef_3 : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, aux_decl_372 x ≤ H) → #U ≤ M

def AuxNs2983 : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => aux_sym_6190 e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def numberFieldFinrankLogDef_67 (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ aux_sym_6190 (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, aux_sym_61 p s = 0 ∧ ∀ j, aux_sym_61 p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (aux_sym_61 p (t j - 1)) : ℝ) * aux_sym_4393 p ≤ ∑ p ∈ Q, aux_sym_4393 p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def auxDef_3054 : Prop := AuxNs3435 → ∀ G, AuxNs3019.AuxNs4405.auxDef_4412 G → numberFieldFinrankLogDef_67 G

def auxDef_9870 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, aux_decl_372 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def AuxNs2800 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', aux_decl_372 (φ x) = aux_decl_372 x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, aux_sym_4393 p) / finrank ℚ K' ≤ ∑ q ∈ S, aux_sym_4393 q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (aux_sym_61 q (φ x)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (aux_sym_61 p x) : ℝ) * aux_sym_4393 p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, aux_sym_61 q (φ x) = 0) → ∀ p ∉ Q, aux_sym_61 p x = 0

def intermediateFieldNumberFieldRingHomDef : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def numberFieldFinrankFinsetDef_24 : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, aux_sym_61 q s = 0 ∧ ∀ j, aux_sym_61 q (u j) = 0) → aux_decl_372 s ≤ T → (∀ j, aux_decl_372 (u j) ≤ T) →
    ¬ aux_sym_6190 e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤
        ∑ q ∈ S, aux_sym_4393 q + a * T + ε * ∑ j, aux_decl_372 (u j) + C₁

def auxDef_1652 : Prop := AuxNs3435 → auxDef_9870 → AuxNs2800 → intermediateFieldNumberFieldRingHomDef → ∀ G : ℕ → ℕ, numberFieldFinrankLogDef_67 G → numberFieldFinrankFinsetDef_24

def numberFieldFinrankDef_28 : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ AuxNs253 K κ K₁ R₀

def AuxNs6505 : Prop := numberFieldFinrankLogDef_24 → numberFieldDef_3 → AuxNs2983 → numberFieldFinrankFinsetDef_24 → numberFieldFinrankDef_28

def auxDef_7477 : Prop := AuxNs6261 → numberFieldFinrankFinsetDef_20

structure AuxNs5867 : Prop where
  aux_sym_1560 : logDef_2
  aux_sym_2351 : auxDef_6415
  aux_sym_10070 : auxDef_5788
  fld_732 : auxDef_5018
  fld_2055 : auxDef_4067
  aux_sym_7682 : auxDef_1916
  aux_sym_4194 : complexNormLogDef
  aux_sym_7159 : auxDef_9083
  aux_sym_1407 : numberFieldLogFinsetDef_2
  count : AuxNs20
  aux_sym_2879 : numberFieldLogFinsetDef
  fld_2537 : numberFieldFinsetDef_12
  fld_2983 : AuxNs5193
  aux_sym_590 : numberFieldFinsetDef_3
  fld_2748 : auxDef_2485
  aux_sym_9221 : auxDef_3559
  aux_sym_8002 : numberFieldFinrankLogDef_24
  aux_sym_4360 : numberFieldDef_3
  aux_sym_5775 : AuxNs2983
  aux_sym_6974 : auxDef_3054
  aux_sym_8815 : auxDef_9870
  descend : AuxNs2800
  aux_sym_9217 : intermediateFieldNumberFieldRingHomDef
  fld_892 : auxDef_1652
  aux_sym_8346 : AuxNs6505
  fld_648 : auxDef_7477

theorem AuxNs5867.aux_sym_216 (s : AuxNs5867) : Core :=
  s.aux_sym_9221 s.aux_sym_1560 (s.fld_732 (s.aux_sym_2351 s.aux_sym_1560) (s.aux_sym_10070 s.aux_sym_1560))
    (s.fld_2055 s.aux_sym_1560) (s.aux_sym_7682 s.aux_sym_1560) (s.aux_sym_7159 s.aux_sym_1560 s.aux_sym_4194) s.aux_sym_2879
    s.aux_sym_1407 s.count
    (s.fld_2748 s.aux_sym_1560 (s.fld_2055 s.aux_sym_1560) (s.aux_sym_7682 s.aux_sym_1560) s.fld_2537 s.fld_2983 s.aux_sym_590)

theorem AuxNs5867.aux_lem_16858 (s : AuxNs5867) (sizes : AuxNs3435) {G : ℕ → ℕ} (frame : AuxNs3019.AuxNs4405.auxDef_4412 G) :
    numberFieldFinrankDef_28 :=
  s.aux_sym_8346 s.aux_sym_8002 s.aux_sym_4360 s.aux_sym_5775
    (s.fld_892 sizes s.aux_sym_8815 s.descend s.aux_sym_9217 G (s.aux_sym_6974 sizes G frame))

theorem AuxNs5867.aux_sym_1114 (s : AuxNs5867) (sizes : AuxNs3435) {G : ℕ → ℕ} (frame : AuxNs3019.AuxNs4405.auxDef_4412 G) :
    AuxNs6261 ∧ numberFieldFinrankFinsetDef_20 := by
  have sp : AuxNs6261 := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.aux_sym_216 η hη
    obtain ⟨R₀, -, hR₀⟩ := s.aux_lem_16858 sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC h_step_21031 h_step_30890 hAN hBN h_step_12645 hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC h_step_21031 h_step_30890 hAN hBN h_step_12645 hN h.1 h.2)
  exact ⟨sp, s.fld_648 sp⟩

end AuxNs3019.AuxNs6261
