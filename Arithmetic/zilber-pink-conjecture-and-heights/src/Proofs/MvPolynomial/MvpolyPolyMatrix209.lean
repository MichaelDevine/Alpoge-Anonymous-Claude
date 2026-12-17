import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs6498
open aux_sym_9078.aux_sym_6091 (AuxNs3849)

def mvpolyPolyIdealDef_3 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def auxDef_3731 : Prop := ∀ (D : AuxStruct54) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.aux_sym_8996 D q (𝒜 i) ∧ H.aux_sym_8996 D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.aux_sym_5807 M, ∃ δ ∈ D.aux_sym_5807 3, 𝒜 i * aux_sym_5088 γ = aux_sym_5088 δ * 𝒜 i) ∧ ∀ α, H.aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i
def auxDef_595 : Prop := auxDef_10322 fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.aux_sym_9612 V A → ∀ g ∈ m.Γ, ∀ x, m.aux_sym_2711 V A (g • x) x → g ∈ A) ∧
  (m.AuxNs34 A → ∀ x x', m.aux_sym_2711 V m.Γ x x' → ∃ g ∈ m.Γ, m.aux_sym_2711 V A (g • x) x')
def auxDef_3080 : Prop := auxDef_10322 fun _ m V p => ∀ A, m.AuxNs34 A → ¬ p ∣ A.relIndex m.Γ → m.aux_sym_9612 V A
def auxDef_13006 : Prop := auxDef_10322 fun T m V _ => ∀ A σ Φ c, m.AuxNs34 A → m.aux_sym_9612 V A → T.AuxNs6449 σ Φ → AuxNs3849 V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.aux_sym_35 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.aux_sym_3628 V c → m.AuxNs243 aux_sym_4014 c → T.aux_sym_8306 σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.AuxNs417 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.aux_sym_3628 V x → V.valuation (T.ev x (Φ f - f)) < 1
def complexDef_114 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p (g : T.G), AuxStruct77 m V p → (∀ x, m.AuxNs243 aux_sym_4014 x → m.aux_sym_3628 V x → ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x)) →
  (∀ x, m.aux_sym_3628 V x → ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x)) ∧ ∀ w, m.AuxNs417 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def auxDef_11297 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p (g : T.G) A A', T.complexDef_576 → AuxStruct77 m V p → AuxStruct77 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.aux_sym_9612 V A →
  m'.aux_sym_9612 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.aux_sym_3628 V (s • x)) ↔ ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x)) → m.AuxNs199 V m' g
def auxDef_11956 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412), (∀ g, aux_sym_3372 fun _ V => m.AuxNs199 V m' g) ∧ ∀ x, m.AuxNs243 aux_sym_4014 x → aux_sym_3372 fun _ V => m.aux_sym_3628 V x
def auxDef_9806 : Prop := ∀ (T : aux_sym_6157) (_ : T.aux_sym_6412) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.aux_sym_235 j f →
  (∀ i, T.aux_sym_235 j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    aux_sym_3372 fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : aux_sym_6157} {D D' : AuxStruct54} (o : AuxNs895 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def AuxNs5727 (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.aux_sym_5807 N, α * o.mat g = aux_sym_3395 γ.1 * α
def aux_sym_283 (x : T.X) : aux_sym_3583 D'.n ℝ := aux_sym_79 α (o.pr x)
end
def auxDef_3778 (P : ∀ (T : aux_sym_6157) (D D' : AuxStruct54) (_ : AuxNs895 T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.AuxNs171), T.aux_sym_6412 → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, aux_sym_10430 D D' d α) → Is o α C 3 m → P T D D' o α C m
def aux_sym_9507 {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def primeComplexDef_21 : Prop := auxDef_3778 fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, aux_sym_283 o α x = y ∧ (aux_sym_9507 C y → m.AuxNs243 aux_sym_4014 x)) ∧ (∀ x, aux_sym_283 o α x ∈ D'.X ∧
    (m.AuxNs243 aux_sym_4014 x → aux_sym_9507 C (aux_sym_283 o α x)) ∧ (∀ x', aux_sym_283 o α x = aux_sym_283 o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : aux_sym_360 p), (∃ s : ℂˣ, m.aux_sym_3628 v.V (s • x)) ↔ auxDef_8790 v C (aux_sym_283 o α x)) ∧
  (∀ d δ, aux_sym_10430 D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → aux_sym_283 o α (g • x) = aux_sym_79 δ (aux_sym_283 o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, AuxNs5727 o α N A ∧ m.AuxNs34 A ∧ ∀ p, p.Prime → N ∈ auxDef_501 D'.n p → ¬ p ∣ A.relIndex m.Γ
def complexDef_137 : Prop := auxDef_3778 fun _ _ _ o α C m => ∀ p (v : aux_sym_360 p) N A, AuxStruct77 m v.V p → 0 < N → 3 ∣ N → AuxNs5727 o α N A → m.aux_sym_9612 v.V A →
  ∀ x x', aux_sym_5458 v C N 0 (aux_sym_283 o α x) (aux_sym_283 o α x') ↔ ∃ s s' : ℂˣ, m.aux_sym_2711 v.V A (s • x) (s' • x')
def complexDef_179 : Prop := auxDef_3778 fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.AuxNs1714 σ y y' u → 0 < N → AuxNs5727 o α N A →
  m.AuxNs34 A → aux_sym_2711 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.AuxNs6449 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.aux_sym_35 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.AuxNs1714 σ (aux_sym_283 o α x) (aux_sym_283 o α x') v → aux_sym_2711 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.aux_sym_8306 σ Φ A x x'
def auxDef_899 : Prop := ∀ (D D' : AuxStruct54) (C : D.AuxNs171) (C' : D'.AuxNs171) σ d α y y' u, aux_sym_10430 D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.AuxNs1714 σ y y' u →
  aux_sym_2711 (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.AuxNs1714 σ (aux_sym_79 α y) (aux_sym_79 α y') v ∧ aux_sym_5838 u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, aux_sym_2711 (Q ^ j) (u (Q ^ j)) 1) → ∀ j, aux_sym_2711 (Q ^ j) (v (Q ^ j)) 1
def auxDef_692 : Prop := ∀ (D : AuxStruct54) y, D.aux_sym_3590 y → ∀ A B : aux_sym_5046 D.n ℚ, (∀ a, aux_sym_2902.aux_sym_8701 D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def aux_sym_3254 (V : ValuationSubring ℂ) {D : AuxStruct54} (C : D.AuxNs171) (Q : ℕ) (s : Finset ℂ) (y : aux_sym_3583 D.n ℝ) : Prop := aux_sym_9507 C y ∧
  ∀ σ, AuxNs3849 V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.AuxNs1714 σ y y u ∧ ∀ j, aux_sym_2711 (Q ^ j) (u (Q ^ j)) 1
def primeDef_35 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) y p (v : aux_sym_360 p), D.aux_sym_3590 y → p.Prime → ∃ s, ∀ Q ∈ auxDef_501 D.n p, aux_sym_3254 v.V C Q s y
def auxDef_11869 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), aux_sym_3372 fun p V => ∀ h y, aux_sym_9507 C y → auxDef_8790 (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ auxDef_501 D.n p, aux_sym_3254 V C Q s y
def aux_sym_7644 {p : ℕ} (v : aux_sym_360 p) {D : AuxStruct54} (C : D.AuxNs171) (y : aux_sym_3583 D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def auxDef_10502 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ q, 0 < q ∧ aux_sym_3372 fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, aux_sym_7644 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, aux_sym_10430 D D q α ∧ aux_sym_7644 ⟨V, h⟩ C (aux_sym_79 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (auxDef_8790 ⟨V, h⟩ C (aux_sym_79 α y) → auxDef_8790 ⟨V, h⟩ C y)
def auxDef_5530 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∃ Q, 0 < Q ∧ aux_sym_3372 fun p V => ∀ h s y, aux_sym_3254 V C Q s y → auxDef_8790 (p := p) ⟨V, h⟩ C y
def auxDef_5076 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412), T.complexDef_576 → aux_sym_3372 fun p V => AuxStruct77 m V p
def auxDef_13982 : Prop := ∀ (D : AuxStruct54), ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, aux_sym_47 γ y = y → γ = 1
def auxDef_13335 : Prop := aux_sym_9078.F.ringHomSubfieldComplexDef_3 → F.auxDef_6035 → F.AuxNs4347 → auxDef_13982 → auxDef_10135 → auxDef_692 → primeDef_35
def auxDef_4027 : Prop := aux_sym_9078.F.ringHomSubfieldComplexDef_3 → F.AuxNs4347 → F.auxDef_6035 → auxDef_13342 → auxDef_5076 → auxDef_595 → auxDef_3080 → auxDef_13006 → auxDef_11956 → primeComplexDef_21 → complexDef_179 → primeDef_35 → auxDef_11869
def auxDef_10669 : Prop := H.auxDef_5346 → auxDef_3731 → auxDef_13342 → auxDef_11956 → auxDef_9806 → primeComplexDef_21 → auxDef_10502
def auxDef_4471 : Prop := aux_sym_9078.F.ringHomSubfieldComplexDef_3 → auxDef_899 → auxDef_10502 → auxDef_5530
def auxDef_13364 : Prop := aux_sym_9078.F.ringHomSubfieldComplexDef_3 → F.auxDef_6035 → auxDef_13982 → auxDef_13342 → auxDef_5076 → auxDef_595 → auxDef_3080 → complexDef_114 → auxDef_11297 → primeComplexDef_21 → complexDef_137 → auxDef_899 → primeDef_35 → auxDef_11869 → auxDef_5530 → ∀ S, auxDef_8567 S

end aux_sym_6671.aux_sym_7922
