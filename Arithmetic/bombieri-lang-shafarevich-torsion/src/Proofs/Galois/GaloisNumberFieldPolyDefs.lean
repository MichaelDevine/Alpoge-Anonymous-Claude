module
public import Proofs.WittVector.WittGaloisNumberField2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

structure AuxNs473 (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  aux_sym_472 : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def aux_sym_10637 (w : aux_sym_7730 L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def AuxNs5301 (w : aux_sym_7730 L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def AuxNs473.aux_sym_7087 {ι : Type} (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, AuxNs5301 w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def aux_sym_388 {ι : Type} (ρ : ι → L) (w : aux_sym_7730 L) (q B : ℕ) : Prop :=
  (∀ i, aux_sym_10637 w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def AuxNs473.aux_sym_5701 {ι : Type} (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q B : ℕ) : Prop := aux_sym_388 Φ.ρ w q B
end

def aux_sym_4554 (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ aux_sym_17 z ≤ h

def numberFieldDef_230 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (aux_sym_10637 w q N (r : L) ↔ N ≤ padicValRat q r)

def AuxNs2421 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def numberFieldPolyCardDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.aux_sym_5701 w q B → a.degree < Fintype.card ι → (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def numberFieldPolyCardDef_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.aux_sym_5701 w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, aux_sym_10637 w q N (aeval (Φ.ρ i) a)

def auxDef_8943 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def galoisNumberFieldAlgHomDef_9 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_7730 L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ aux_sym_10637 w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def auxDef_5240 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : aux_sym_7730 L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, aux_sym_10637 w q 0 (f j g)) → (∀ j, ∃ g, ¬ aux_sym_10637 w q C (f j g)) →
    ∃ g, ∀ j, ¬ aux_sym_10637 w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def AuxNs2800 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ aux_sym_10637 w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ aux_sym_10637 w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def numberFieldPolyAlgHomDef_6 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_7730 L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def galoisNumberFieldPolyDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, auxDef_11916 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, aux_sym_10637 w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def galoisNumberFieldPolyDef_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (w : aux_sym_7730 L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.aux_sym_7087 w i → aux_sym_10637 w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.aux_sym_7087 w i → aux_sym_10637 w q N (aeval (Φ.ρ i) a))

def numberFieldPolyLogDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (S : Finset ℕ) (w : ℕ → aux_sym_7730 L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.aux_sym_5701 (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, aux_sym_10637 (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      aux_sym_4554 b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, aux_sym_10637 (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def numberFieldPolyRingHomDef : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : AuxNs473 L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ aux_sym_4554 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end aux_sym_5167.aux_sym_10678.Loc
