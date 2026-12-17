import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq57
import Proofs.Padic.PadicMatrixDet
import Proofs.Complex.ComplexFinsetCardIff
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6639
open Matrix aux_sym_6671 aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_8015 aux_sym_6671.AuxStruct54
open aux_sym_6671.L (aux_sym_10576)
open aux_sym_6671.aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
def aux_decl_370 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def polyDetPrimeDef_3 : Prop := ∀ n (L : MatrixSumStruct n) (q : ℕ) [Fact q.Prime] (x : (aux_sym_5046 n ℚ_[q])ˣ), (aux_sym_9261 L ℚ).det ≠ 0 → aux_sym_10576 L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (aux_sym_5046 n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ aux_decl_370 n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ aux_decl_370 n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime]
def aux_sym_6738 {X : Prop} {Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (_ : X = primeDef_117 Q) (e : aux_sym_6649 D C p)
    (c : ℕ) : Prop := Q e c
def aux_sym_10149 (e : aux_sym_6649 D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), AuxStruct249 e P γ θ g N N₁ → g.1 ∈ aux_sym_2902 D p →
  (∀ t ∈ T, aux_sym_574 N₂ t ∧ ∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ aux_sym_2902 D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def aux_sym_7508 (Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p), 3 < p → Q e
def AuxNs539 : Prop := aux_sym_7508 fun e => ∀ c₁ c₂ c₃ c₄ h_step_17870, aux_sym_6738 (rfl : auxDef_14198 = primeDef_117 _) e c₁ → aux_sym_6738 (rfl : aux_sym_4504.auxDef_12687 = primeDef_117 _) e c₂ → aux_sym_6738 (rfl : auxDef_4220 = primeDef_117 _) e c₃ →
  aux_sym_6738 (rfl : auxDef_1768 = primeDef_117 _) e c₄ → aux_sym_6738 (rfl : auxDef_11029 = primeDef_117 _) e h_step_17870 → aux_sym_10149 e (2 * c₄ + h_step_17870 + 1)
def auxDef_4563 : Prop := aux_sym_7508 fun {D C p _} e => ∀ c c₁ c₂ c₃, E.AuxStruct65 D → aux_sym_10149 e c → aux_sym_6738 (rfl : auxDef_14198 = primeDef_117 _) e c₁ → aux_sym_6738 (rfl : aux_sym_4504.auxDef_12687 = primeDef_117 _) e c₂ →
  0 < c₃ → aux_sym_6738 (rfl : auxDef_4023 = primeDef_117 _) e c₃ → ∀ (P : aux_sym_3628 e) b γ u t θ N (w : ℕ → aux_sym_5527 D.n) w' 𝔱 U x, AuxStruct50 P b γ → C.AuxNs1714 e.v.σ P.y P.y u → AuxNs6770 u γ →
    Nat.Coprime N p → aux_sym_4504.aux_sym_4578 D t θ N → ad D.L ℝ P.y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 → AuxNs6770 (fun M => (w M).1) w' → aux_sym_3127 e γ θ w'⁻¹ 𝔱 →
    x ∈ D.aux_sym_179 U P.y → (∀ z ∈ 𝔱, w' *ᵥ aux_sym_10311 p z ∈ aux_sym_3568 p U) → (∀ M, AuxNs34 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, aux_sym_3395 (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → AuxNs5718.auxDef_8600 (aux_decl_370 D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def aux_sym_2291 (n : ℕ) : ℕ := (4 * AuxNs4390.K n + 1) ^ n
def aux_decl_230 (n k : ℕ) : ℕ := (n * (aux_sym_2291 n * (4 * AuxNs4390.K n) + 1) ^ (4 * AuxNs4390.K n) + 1 + 1) * (4 * AuxNs4390.K n) * aux_sym_2291 n + n * (n * (k * (aux_sym_2291 n * (4 * AuxNs4390.K n))))
def auxDef_222 (n k : ℕ) : ℕ := ((2 * aux_decl_230 n k + 3) * aux_decl_230 n k * 2 * k + 1) * (n * n + 1)
def auxDef_4012 : Prop := aux_sym_7508 fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.AuxStruct65 D → aux_sym_10149 e c → aux_sym_6738 (rfl : aux_sym_4504.auxDef_12687 = primeDef_117 _) e c₂ → aux_sym_6738 (rfl : auxDef_4023 = primeDef_117 _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (auxDef_222 D.n (aux_decl_370 D.n) + (auxDef_222 D.n (aux_decl_370 D.n) + 1) * auxDef_222 D.n (aux_decl_370 D.n)) ≤ c' →
  ∀ (P : aux_sym_3628 e) b γ u E f x w 𝔱 δ₀ δ, AuxStruct50 P b γ → C.AuxNs1714 e.v.σ P.y P.y u → AuxNs6770 u γ → AuxNs2521.aux_sym_6097 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    AuxNs5718.auxDef_4327 p (p ^ c') δ

end aux_sym_4729.AuxNs6639
