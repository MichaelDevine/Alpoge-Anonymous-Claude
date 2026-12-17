import Proofs.MvPolynomial.MvpolyPolyLaurent11
import Proofs.Matrix.MatrixDetSubmodule64

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_8820
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_4504
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (aux_sym_78 aux_sym_2003)
open AuxNs6498 (aux_decl_38 aux_sym_79)

structure aux_sym_6412 (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) {l : ℕ} (H : AuxNs4060 D.n l) (P : aux_sym_5046 D.n ℂ) : Prop where
  aux_sym_7269 : AuxNs6498.aux_sym_6058 D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  aux_sym_1814 : ∀ x, P *ᵥ x ∈ aux_sym_13 𝔱 ↔ x ∈ aux_sym_8497 H
  sj : ∀ σ : aux_sym_5908, AuxNs1334 H H (P⁻¹ * P.map σ)
def auxDef_6029 : Prop := ∀ D C (g : AuxStruct292 D C), aux_sym_6412 D g.𝔱 g.H₀ g.P₀
def auxDef_3777 : Prop := ∀ D 𝔱 l (H : AuxNs4060 D.n l) P, Top.auxDef_13952 D → aux_sym_6412 D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (aux_sym_135 D.y₀) (S σ (P *ᵥ aux_sym_8738 o)) ≠ 0) ∧ ∃ W, AuxNs3201 D.L W ∧ P *ᵥ aux_sym_8738 o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ aux_sym_8738 o) = c • P *ᵥ aux_sym_8738 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ aux_sym_8738 o)) z = 0
def submoduleComplexDef_28 : Prop := ∀ D 𝔱 l (H : AuxNs4060 D.n l) P s op m ν h h_step_41578, aux_sym_6412 D 𝔱 H P → AuxNs6463 H s op m ν h → H.wt h_step_41578 ≠ 0 →
  B D.L (aux_sym_135 D.y₀) (P *ᵥ aux_sym_8738 h_step_41578) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : aux_sym_5908, (P⁻¹ * P.map σ) a h_step_41578 ≠ 0) →
  ∃ T, AuxNs6498.finrankDef_2 D.y₀ 𝔱 T ∧ aux_sym_13 T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ aux_sym_8738 o ∨ v = P *ᵥ aux_sym_8738 (op o)}
def complexDef_388 : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.ringHomDef_149 w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.ringHomDef_149 ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def primeComplexDef_6 : Prop := ∀ (D : AuxStruct54) p (v : AuxNs6498.aux_sym_360 p) (g g' : aux_sym_5046 D.n ℂ), ∀ y ∈ D.X, p.Prime → L.aux_sym_10576 D.L g → g * g' = 1 → (∀ σ : aux_sym_5908, g.map σ = g) →
  g *ᵥ aux_sym_135 y = aux_sym_135 y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, aux_decl_38 θ = g ∧ AuxStruct26 D p θ ∧ aux_sym_79 θ y = y
def AuxNs3054 : Prop := primeDef_117 fun {D _ p _} e _ => (∃ P P' : aux_sym_5046 D.n e.W, aux_sym_4323 e P = e.P₀ ∧ aux_sym_4323 e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : aux_sym_3583 D.n e.W) (k : ℕ),
  (∀ (σ : aux_sym_5908) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.ringHomDef_149 (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : aux_sym_3583 D.n ℚ) (x' : aux_sym_3583 D.n e.W), aux_sym_135 (aux_sym_8218 a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.ringHomDef_149 (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def AuxNs6120 : Prop := primeDef_117 fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.ringHomDef_149 z = z → ∃ (θ : aux_sym_5046 D.n ℚ) (u : Fin e.l₀ → e.Wˣ), AuxStruct26 D p θ ∧
  aux_sym_79 θ D.y₀ = D.y₀ ∧ aux_decl_38 θ * e.P₀ = e.P₀ * aux_sym_4323 e (aux_sym_2003 e.H₀ u) ∧ (∀ k, e.ringHomDef_149 (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (aux_sym_78 u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : aux_sym_5908) V, aux_sym_9454 e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → aux_sym_78 u w = 1)
def auxDef_3771 : Prop := auxDef_6781 → auxDef_6029 → AuxNs6120 → auxDef_8646

end aux_sym_6671.aux_sym_6390.aux_sym_8820
