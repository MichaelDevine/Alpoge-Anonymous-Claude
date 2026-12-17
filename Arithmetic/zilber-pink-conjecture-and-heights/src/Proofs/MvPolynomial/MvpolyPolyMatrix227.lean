import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation90
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly135

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H
open Matrix Complex MvPolynomial aux_sym_6671.AuxStruct54
abbrev aux_sym_5078 {n : ℕ} (γ : aux_sym_5046 n ℤ) : aux_sym_5046 n ℚ := γ.map Int.cast

def mvpolyComplexEventuallyDef_14 : Prop := auxDef_13075 fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.aux_sym_5807 M, eval (D.co D.y₀ (aux_sym_47 γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W → ∃ (B : Set (aux_sym_3583 D.n ℝ)) (h : aux_sym_3583 D.n ℝ → ℂ) (U : aux_sym_5898 D.n), B ⊆ W ∧ h ∈ aux_sym_9078.F.aux_sym_4243 θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ aux_sym_1032 (D.aux_sym_5807 M) B) ∧
    (∀ f f', D.aux_sym_8435 f → D.aux_sym_8435 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.AuxNs458 U y ∧ B ⊆ D.aux_sym_179 U y ∧ (∀ f, D.aux_sym_8435 f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.aux_sym_179 U y, eval (D.co D.y₀ x) P = 0
def auxDef_7877 : Prop := ∀ (D : AuxStruct54) (c : D.AuxNs3719), ∃ π : Fin 5 → aux_sym_5046 D.n ℚ, (∀ j, π 4 *ᵥ aux_sym_7755 (c.N j) = aux_sym_7755 (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.AuxNs199 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def complexNormExpDef_10 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.AuxNs3719,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ complexNormFinsetDef_15 D θ 𝒯 y
def auxDef_11674 : Prop := auxDef_7877 → complexNormExpDef_10 → auxDef_5346

variable {D : AuxStruct54} (C : D.AuxNs171)
structure aux_sym_10258 (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (aux_sym_5046 D.n ℚ)) {m : ℕ} (b : Fin m → aux_sym_5046 D.n ℚ → aux_sym_3583 D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, aux_sym_8996 D q α ∧ aux_sym_8996 D q α⁻¹ ∧ ∀ a, D.AuxStruct153 (3 * q ^ 2) (k * j) (b a α)
  aux_sym_8472 : ∀ α ∈ 𝒜, ∀ γ ∈ D.aux_sym_5807 3, α * aux_sym_5078 γ.1 ∈ 𝒜 ∧ aux_sym_5078 γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (aux_sym_5078 γ.1 * α) x = b a α x ∧
    b a α (aux_sym_47 γ x) = D.aux_sym_9256 (γ.1.map Int.cast) x ^ (k * j) * b a (α * aux_sym_5078 γ.1) x
  aux_sym_7594 : ∀ σ x x' u, σ ζ = ζ → C.AuxNs1714 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.AuxNs1714 σ (aux_sym_192 D α x) x'' u'' ∧ aux_sym_5838 u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.AuxNs458 U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.aux_sym_5807 3, ∀ v ∈ U, β *ᵥ v = (aux_sym_5078 δ.1 * α) *ᵥ v
  core : ∀ U, D.AuxNs458 U D.y₀ → ∀ w : aux_sym_5046 D.n ℤ, IsCoprime w.det q →
    (∀ x, aux_sym_2711 (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, aux_sym_7755 v ∈ U.map α.mulVecLin → ∃ v', (α * aux_sym_5078 w * α⁻¹) *ᵥ aux_sym_7755 v = aux_sym_7755 v') →
      D.aux_sym_179 U D.y₀ = D.X → ∀ v, aux_sym_7755 v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def auxDef_2703 (S : aux_sym_10109) : Prop := ∀ D : AuxStruct54, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.AuxStruct153 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (aux_sym_5046 D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ aux_sym_10258 (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def auxDef_7940 : Prop := auxDef_5492 → mvpolyComplexEventuallyDef_14 → polyPrimeEvalDef_18 → N.aux_sym_556 → N.complexDef_537 → ∀ S, auxDef_2703 S
def auxDef_510 : Prop := auxDef_12687 → auxDef_2420 → auxDef_5492 → mvpolyComplexEventuallyDef_14 → auxDef_5346 → ∀ S, aux_sym_7072 S
def auxDef_2009 : Prop := auxDef_12687 → auxDef_2420 → auxDef_1901 → auxDef_4396 → aux_sym_122 → auxDef_5492 → finrankDef_51 → auxDef_10135 → complexNormExpDef_10 → N.intermediateFieldMvpolyPolyDef_2 → N.auxDef_9151 → N.finsetDef_159 →
  ∀ S, auxDef_2703 S → auxDef_37 S → numberFieldFinrankLogDef_56 S
end aux_sym_6671.H
