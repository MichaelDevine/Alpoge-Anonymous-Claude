import Proofs.Derivation.DerivationMatrixIdeal4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix IsLocalRing
open aux_sym_7836 (AuxNs4060)
structure aux_sym_2464 (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  aux_sym_7164 : aux_sym_5566.idealDef W ϖ ∧ aux_sym_5566.idealDef O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  aux_sym_7045 : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  aux_sym_7594 : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.AuxNs199 (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.AuxNs346 {ε : ℕ} {F : Subfield ℂ} (T : aux_sym_2464 p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.AuxNs199 τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.AuxNs199 τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def AuxNs6879 : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.AuxNs199 τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def subfieldComplexDef_5 : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : aux_sym_2464 p ε e.K F), e.AuxNs346 T
def auxDef_1502 : Prop := auxDef_6781 → AuxNs6879 → subfieldComplexDef_5
def auxDef_2625 : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), aux_sym_5566.AuxNs149 c (⊤ : Subring K) →
  ∀ g : aux_sym_5046 _ K, g.map ι ∈ aux_sym_5566.G H Λ ⊤ → g ∈ aux_sym_5566.G H Λ ⊤
def AuxNs6120 : Prop := ∀ s : AuxStruct242, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.toAuxStruct242 = s → c < p → ∀ (F : Subfield ℂ) (T : aux_sym_2464 p ε e.K F), e.AuxNs346 T →
  ∀ Λ ϱ (B : ℕ), e.AuxNs104 Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ aux_sym_5566.T e.H ⊤, ∃ h_step_25787 ∈ aux_sym_5566.G e.H Λ (⊤ : Subring F),
    h_step_25787.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * h_step_25787 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), h_step_25787⁻¹ * h_step_25787.map g ∈ aux_sym_5566.N e.H Λ T.O.toSubring
def aux_decl_621 : Prop := auxDef_2625 → AuxNs6120
def auxDef_9967 : Prop := aux_sym_5566.AuxNs366 fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  aux_sym_5566.idealDef O v → aux_sym_5566.AuxNs149 c O.toSubring → ∀ k ∈ aux_sym_5566.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : aux_sym_3583 _ F, AuxNs1402 H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ AuxNs6441 H μ (k * ex H Z)
def aux_sym_918 {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : aux_sym_5046 n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def auxDef_11668 : Prop := aux_sym_5566.AuxNs366 fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : aux_sym_2464 p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → AuxNs2424.AuxNs6111 H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ aux_sym_5566.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ aux_sym_5566.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ aux_sym_5566.N H Λ T.O.toSubring) →
  ∃ h ∈ aux_sym_5566.G H Λ (⊤ : Subring K), (∃ k ∈ aux_sym_5566.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.aux_sym_9569 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ aux_sym_5566.G H Λ (⊤ : Subring K), aux_sym_918 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ aux_sym_5566.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ aux_sym_5566.G H Λ T.W.toSubring ∧
    ∃ w ∈ aux_sym_5566.N H Λ (⊤ : Subring F), ∃ k ∈ aux_sym_5566.G H Λ T.O.toSubring, aux_sym_918 T.O T.v k ∧ AuxNs6441 H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def auxDef_2713 : Prop := aux_sym_5566.auxDef_4223 → aux_sym_5566.auxDef_3080 → auxDef_11668
def auxDef_9611 : Prop := subfieldComplexDef_5 → auxDef_2625 → AuxNs6120 → auxDef_9967 → auxDef_11668 → auxDef_1748

end aux_sym_6671.aux_sym_4504
