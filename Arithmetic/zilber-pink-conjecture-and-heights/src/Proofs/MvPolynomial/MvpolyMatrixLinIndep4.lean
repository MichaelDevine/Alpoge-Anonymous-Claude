import Proofs.MvPolynomial.MvpolyPolyMatrix54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
namespace F

def linIndepComplexCardDef : Prop := ∀ (D : AuxStruct54) (M : ℕ) U y, 0 < M → 3 ∣ M → D.aux_sym_5787 U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.AuxStruct153 M w (f i)) → (LinearIndependent ℂ fun i (x : D.aux_sym_179 U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.aux_sym_5355 U y
def auxDef_11976 : Prop := ∀ (D : AuxStruct54) U y, D.aux_sym_5787 U y → ∃ (Φ : (Fin (D.aux_sym_5355 U y) → ℂ) → aux_sym_3583 D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.aux_sym_179 U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def continuousDef_14 : Prop := ∀ D : AuxStruct54, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def auxDef_12005 : Prop := ∀ (D : AuxStruct54) (M : ℕ) (κ : Type) [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ aux_sym_1032 (D.aux_sym_5807 M) K
def mvpolyComplexAevalDef_8 : Prop := auxDef_13075 fun D _ κ _ θ => ∀ U y c₀, D.aux_sym_5787 U y → ∀ q : Fin (D.aux_sym_5355 U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.aux_sym_5355 U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.aux_sym_179 U y, θ x c₀ ≠ 0 → eval (aux_sym_9078.F.aux_sym_138 θ c₀ x) (aeval q R) = 0
end F

end aux_sym_6671
