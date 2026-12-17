import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix33
import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 NumberField
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647 aux_sym_3308)
open AuxNs2521 (aux_sym_6097 aux_sym_10453 aux_sym_8954)

variable {D : AuxStruct54} {p : ℕ} [Fact p.Prime]
def AuxNs2435 {n : ℕ} (L : MatrixSumStruct n) {F : Type} [Field F] [CharZero F] (g : aux_sym_5046 n F) : Prop :=
  g.map (algebraMap F (AlgebraicClosure F)) ∈ Submonoid.closure
    {u | ∃ x, IsNilpotent (ad L (AlgebraicClosure F) x) ∧ u = IsNilpotent.exp (ad L (AlgebraicClosure F) x)}
def auxDef_4023 : Prop := primeDef_117 fun {D _ p _} e c => (∀ g ∈ e.aux_sym_6952, ∀ q, AuxNs2435 D.L (g.map (· q))) ∧
  ∀ g ∈ aux_sym_2902 D p, Lie.AuxNs120 D.L g ∧ g ^ c ∈ e.aux_sym_6952
def polyFinrankDef_3 : Prop := ∀ (D : AuxStruct54) 𝔱 x, AuxNs6081 D 𝔱 x → (∀ δ, AuxNs742 D 𝔱 δ → (∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) →
  ∀ (F : Type) [Field F] [CharZero F] (g : aux_sym_5046 D.n F), AuxNs2435 D.L g → g * δ.map Rat.cast = δ.map Rat.cast * g →
    ∀ a ∈ 𝔱, (g *ᵥ fun i => (a i : F)) = fun i => (a i : F)) ∧
  ∃ t, aux_sym_7755 t ∈ 𝔱 ∧ D.n ≤ (minpoly ℚ (ad D.L ℚ (aux_sym_7755 t))).natDegree - 1 + Module.finrank ℚ 𝔱
def aux_sym_9778 (a : aux_sym_5046 D.n (aux_sym_1633 p)) (𝔱 : aux_sym_5898 D.n) (g : aux_sym_5046 D.n (aux_sym_1633 p)) : Prop := ∀ x ∈ 𝔱, (a * g) *ᵥ a⁻¹ *ᵥ aux_sym_10311 p x = aux_sym_10311 p x
def aux_sym_3127 {C : D.AuxNs171} (e : aux_sym_6649 D C p) (γ : aux_sym_5046 D.n (aux_sym_1633 p)) (θ : aux_sym_5046 D.n ℚ) (a : aux_sym_5046 D.n (aux_sym_1633 p)) (𝔱 : aux_sym_5898 D.n) : Prop :=
  a ∈ aux_sym_8795 D p 3 ∧ (∃ x, AuxNs6081 D 𝔱 x) ∧ ∀ g ∈ e.aux_sym_6952, (g * γ = γ * g ∧ g * aux_sym_4055 p θ = aux_sym_4055 p θ * g ↔ aux_sym_9778 a 𝔱 g) ∧
    ∀ g' ∈ e.aux_sym_6952, aux_sym_9778 a 𝔱 g → aux_sym_9778 a 𝔱 g' → g * g' = g' * g
def aux_sym_3568 (p : ℕ) (U : aux_sym_5898 D.n) : Submodule (aux_sym_1633 p) (aux_sym_3583 D.n (aux_sym_1633 p)) := Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))
def aux_sym_2321 : Prop := primeDef_117 fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → AuxStruct27 D U t y →
  C.AuxNs1714 e.v.σ y y u → AuxNs6770 u γ → aux_sym_2711 r₀ (u r₀) 1 → aux_sym_8954 r₀ u t → aux_sym_4578 D t θ N → a ∈ aux_sym_8795 D p 3 → AuxNs6081 D 𝔱 x → aux_sym_9778 a 𝔱 γ → 0 < f →
  AuxNs742 D 𝔱 δ → aux_sym_4055 p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : aux_sym_5046 D.n ℚ), 0 < m ∧ AuxNs742 D 𝔱 θ' ∧ aux_sym_4055 p θ' * a = a * aux_sym_4055 p θ ^ m) →
  aux_sym_3127 e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ aux_sym_10311 p z ∈ aux_sym_3568 p U) ∧ ∀ g ∈ e.aux_sym_6952, aux_sym_9778 a 𝔱 g → g *ᵥ aux_sym_10311 p (aux_sym_7755 t) = aux_sym_10311 p (aux_sym_7755 t) ∧
    ∀ z ∈ U, g *ᵥ aux_sym_10311 p z ∈ aux_sym_3568 p U
def polyCoprimeLogDef : Prop := aux_sym_3416 → primeDef_117 fun {D _ p _} e c => ∀ (P : aux_sym_3628 e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), AuxStruct50 P b γ → Nat.Coprime N p →
  AuxNs6498.aux_sym_10430 D D N θ → AuxNs6498.aux_sym_79 θ P.y = P.y → aux_sym_4055 p θ * γ = γ * aux_sym_4055 p θ → aux_sym_3127 e γ θ a 𝔱 → AuxNs742 D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → aux_sym_10647 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, aux_sym_8204 P γ η j' ∧ aux_sym_9778 a 𝔱 η ∧ AuxNs3969 N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ AuxNs2335 D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def auxDef_6945 : Prop := primeDef_117 fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, ∀ (E : AuxStruct153 e) (δ : aux_sym_5046 D.n ℚ) x (N : ℕ),
  e.AuxNs104 Λ ϱ → e.AuxNs742 ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * AuxNs6498.aux_decl_38 δ →
  x ∈ D.X → AuxNs6498.aux_sym_10430 D D N δ → AuxNs6498.aux_sym_79 δ x = x → ∃ h_step_25787, ∃ B : ℕ, e.AuxNs104 Λ h_step_25787 ∧ (∀ g, e.AuxNs742 ϱ g → e.AuxNs742 h_step_25787 g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (h_step_25787 i i') ≤ p ^ B
def auxDef_11029 : Prop := primeDef_117 fun {D _ p _} e c => ∀ (P : aux_sym_3628 e) b γ (S : Submonoid (aux_sym_5046 D.n (aux_sym_1633 p))) (N : ℕ), AuxStruct50 P b γ →
  (∀ η ∈ S, η ∈ e.aux_sym_6952 ∧ aux_sym_22 P (P.aux_decl_212 η) ∧ η * γ = γ * η ∧ AuxNs3969 N η) → (S : Set (aux_sym_5046 D.n (aux_sym_1633 p))).encard ≤ p ^ c
def auxDef_4563 : Prop := primeDef_117 fun {D C p _} e c => ∀ (P : aux_sym_3628 e) b γ u t θ N (w : ℕ → aux_sym_5527 D.n) w' 𝔱 U x, AuxStruct50 P b γ →
  C.AuxNs1714 e.v.σ P.y P.y u → AuxNs6770 u γ → Nat.Coprime N p → aux_sym_4578 D t θ N → ad D.L ℝ P.y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 →
  AuxNs6770 (fun M => (w M).1) w' → aux_sym_3127 e γ θ w'⁻¹ 𝔱 → x ∈ D.aux_sym_179 U P.y → (∀ z ∈ 𝔱, w' *ᵥ aux_sym_10311 p z ∈ aux_sym_3568 p U) →
  (∀ M, AuxNs34 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) → aux_sym_7836.Sub p ((N * p) ^ c) U t P.y x u w 𝔱
def auxDef_4012 : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → primeDef_117 fun {_ C p _} e c => ∀ (P : aux_sym_3628 e) b γ u E f x w 𝔱 δ₀ δ, AuxStruct50 P b γ →
  C.AuxNs1714 e.v.σ P.y P.y u → AuxNs6770 u γ → aux_sym_6097 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → aux_sym_7836.auxDef_2239 p (p ^ c) u w δ
def auxDef_4243 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ 𝔱 x δ₀ δ (N N' : ℕ), AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 δ₀ → AuxNs742 D 𝔱 δ → aux_sym_10647 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, aux_sym_10647 (d * N') δ)

def auxDef_12506 (S : aux_sym_10109) : Prop := aux_sym_3416 → ∀ D, Top.auxDef_13952 D → Lie.AuxNs46 D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_10453 D r₀ y → (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → AuxStruct27 D U t y → D.AuxNs313 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : AuxNs5604 p) γ, AuxNs2424.aux_sym_7783 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).AuxNs1714 v.σ y y γ → aux_sym_2711 r₀ (γ r₀) 1 → aux_sym_8954 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, aux_sym_6097 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ aux_sym_3308 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        aux_sym_7836.Sub p E U t y x γ w 𝔱
def Core (S : aux_sym_10109) : Prop := primeComplexDef S ∧ auxDef_3463 S ∧ auxDef_692 ∧ auxDef_4256 ∧ auxDef_14198 ∧ auxDef_12687 ∧ auxDef_4023 ∧ auxDef_369 ∧ auxDef_4220 ∧ auxDef_12168 ∧ AuxNs2517 ∧ auxDef_11570 ∧ auxDef_9234 ∧ auxDef_12418 ∧ auxDef_9208 ∧
  polyFinrankDef_3 ∧ auxDef_4243 ∧ auxDef_6686 ∧ auxDef_996 ∧ auxDef_10135
def auxDef_3322 : Prop := ∀ S, Core S → auxDef_7494 → auxDef_4012 → AuxNs2424.auxDef_591 S
def auxDef_3882 : Prop := ∀ S, Core S → auxDef_6805 S → aux_sym_2880 S → submoduleDef_141 → aux_sym_2321 → polyCoprimeLogDef → auxDef_6945 → auxDef_4563 → auxDef_12506 S

end aux_sym_6671.aux_sym_4504
