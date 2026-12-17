import Proofs.NumberField.NumberFieldMvpolyPoly134
import Proofs.Matrix.MatrixComplexNorm39
import Proofs.MvPolynomial.MvpolyMatrixDet207

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z
open Matrix Complex MvPolynomial Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8 aux_sym_138)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.aux_sym_298 (AuxStruct68)

def auxDef_9645 (P : ∀ (D : AuxStruct54) (κ : Type) [Fintype κ], (aux_sym_3583 D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.AuxStruct153 3 k fun y => θ y i) → P D κ θ 𝒯 k
def auxDef_11178 : Prop := ∀ (D : AuxStruct54) (a : D.AuxNs3719), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_47 γ y ∈ a.set →
  ‖aux_sym_47 γ y‖ ≤ C * (1 + ‖y‖)
def auxDef_9967 : Prop := ∀ (D : AuxStruct54) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → aux_sym_3583 D.n ℝ → ℂ) (a : D.AuxNs3719), 0 < M →
  (∀ i, D.AuxStruct153 M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def auxDef_12228 : Prop := auxDef_9967 → auxDef_11178 → complexNormExpDef_22
def auxDef_2199 : Prop := F.aux_sym_3085 → auxDef_8329 → auxDef_11178 → complexNormExpDef_22 → auxDef_5346
def auxDef_11439 : Prop := ∀ D : AuxStruct54, ∃ (e : ℕ) (u : D.aux_sym_5807 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.aux_sym_5807 3, aux_decl_156 D (aux_sym_47 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def auxDef_9717 : Prop := ∀ (D : AuxStruct54) U y₁, D.aux_sym_5787 U y₁ → ∀ y ∈ D.aux_sym_179 U y₁, ∃ t, aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.aux_sym_179 U y₁, t *ᵥ x ∈ D.aux_sym_179 U y₁
def detComplexAnalyticDef_4 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D) t, aux_sym_4497 D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.aux_sym_9256 (t.map ofReal) (c.pt v) = 1
def aux_sym_6674 {D : AuxStruct54} (c : AuxStruct68 D) {s i ρ ρ' : ℕ} (g : Fin ρ → aux_sym_5046 D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ') (z : aux_sym_8737 s → aux_sym_8737 c.N) (μ : AuxNs133 s i) : aux_sym_8737 s → ℂ :=
  Sum.elim (fun a w => D.aux_sym_9256 (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def aux_sym_5197 : Prop := ∀ (D : AuxStruct54) (c : AuxStruct68 D) U y₁, D.aux_sym_5787 U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → aux_sym_5046 D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.aux_sym_179 U y₁, ∑ a, b a * D.aux_sym_9256 (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : AuxNs133 s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.aux_sym_179 U y₁, ∃ t, aux_sym_4497 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.aux_sym_179 U y₁) → 1 ≤ x →
      (∀ j, AuxNs251 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖aux_decl_357 A (aux_sym_6674 c g P σ z) w‖ ^ 2 ≤ C * aux_decl_156 D y * x ^ e
def auxDef_1268 : Prop := auxDef_9645 fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 3,
  complexNormFinsetDef_15 D θ 𝒯 y * ((1 + ‖aux_sym_47 γ y‖) * (1 + ‖θ y‖ ^ 2 * aux_decl_156 D y ^ k)) ^ c ≤ C
def auxDef_9166 : Prop := auxDef_9645 fun D κ _ θ 𝒯 _ => ∀ (c : AuxStruct68 D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, aux_sym_4497 D t →
  r = ε * complexNormFinsetDef_15 D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖aux_sym_138 θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖aux_sym_138 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => aux_sym_138 θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def aux_sym_8091 : Prop := auxDef_9645 fun D κ _ θ 𝒯 _ => ∀ (c : AuxStruct68 D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, aux_sym_4497 D t →
  ∃ (α : aux_sym_5046 D.n ℚ) (i₀ : κ), aux_sym_8996 D q α ∧ (∀ j, ‖aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : aux_sym_8737 s → Fin s → aux_sym_8737 s) (v : aux_sym_8737 s → aux_sym_8737 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, AuxNs251 A i (fun w' => aux_sym_138 θ i₀ (aux_sym_192 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, AuxNs251 A i (fun w' => v w' j - v₁ j) w x') ∧ complexNormFinsetDef_15 D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def AuxNs3713 : Prop := auxDef_13075 fun D _ κ _ θ => ∀ (c : AuxStruct68 D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (aux_sym_138 θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (aux_sym_138 θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (aux_sym_138 θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ aux_sym_138 θ c₀ x = u) → aux_sym_138 θ c₀ (c.pt (ψ u)) = u
def complexAnalyticEventuallyDef_7 : Prop := auxDef_13075 fun D _ κ _ θ => ∀ (c : AuxStruct68 D) s (η : κ → ℂ) (I : Fin s → κ) (z : aux_sym_8737 s → aux_sym_8737 c.N) c₁, ∀ p ∈ D.X, AuxNs2654 η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → aux_sym_4509 η I (fun w => aux_sym_138 θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.aux_sym_5787 U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.aux_sym_179 U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → aux_sym_5046 D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.aux_sym_9256 (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.aux_sym_179 U p, ∑ a, b a * D.aux_sym_9256 (g a) x = 0
section
variable {D : AuxStruct54} (C : D.AuxNs171) (M : ℕ) {a : ℕ} (𝒜 : Fin a → aux_sym_5046 D.n ℚ)
def aux_sym_36 (c₀ : Fin (C.r M)) (x : aux_sym_3583 D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (aux_sym_138 (C.θ M) c₀ x) fun j => aux_sym_138 (C.θ 3) j.2.1 (aux_sym_192 D (𝒜 j.1) x) j.2.2
def AuxNs5727 : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, aux_sym_8996 D q (𝒜 i) ∧ aux_sym_8996 D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.aux_sym_5807 M, ∃ δ ∈ D.aux_sym_5807 3, 𝒜 i * aux_sym_5088 γ = aux_sym_5088 δ * 𝒜 i
end
def auxDef_3731 : Prop := ∀ (D : AuxStruct54) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → AuxNs5727 M 𝒜) ∧ ∀ α, aux_sym_8996 D q α → ∃ i, ∃ δ ∈ D.aux_sym_5807 3, α = aux_sym_5088 δ * 𝒜 i
def AuxNs6879 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M a (𝒜 : Fin a → aux_sym_5046 D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, AuxNs5727 M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.AuxNs1714 σ x x' u → aux_sym_2711 M (u M) 1 → ∀ c₀ j, σ (aux_sym_36 C M 𝒜 c₀ x j) = aux_sym_36 C M 𝒜 c₀ x' j
def AuxNs4880 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M a (𝒜 : Fin a → aux_sym_5046 D.n ℚ) c₀, AuxNs5727 M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ aux_sym_3093 (aux_sym_36 C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ aux_sym_36 C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (aux_sym_138 (C.θ 3) c₁ p))) (aux_sym_36 C M 𝒜 c₀ p j)
def complexDef_82 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ aux_sym_9380 C x O → C.θ M x c₀ ≠ 0 → C.θ M (aux_sym_47 γ x) c₀ ≠ 0 →
    (∀ b, aux_sym_138 (C.θ M) c₀ x b ∈ O ∧ O.valuation (aux_sym_138 (C.θ M) c₀ (aux_sym_47 γ x) b - aux_sym_138 (C.θ M) c₀ x b) < 1) → γ ∈ D.aux_sym_5807 M
def auxDef_7272 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M a (𝒜 : Fin a → aux_sym_5046 D.n ℚ), AuxNs5727 M 𝒜 → ∃ c : ℕ,
  ∀ y (k : AuxStruct297) [NumberField k] (R : ℝ), C.AuxStruct101 k y → aux_sym_644 C k y R → ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : AuxStruct297) (_ : NumberField k'), (∀ j, aux_sym_36 C M 𝒜 c₀ x j ∈ k') ∧
      aux_sym_2832.aux_sym_7288.finrankLogDef_3 k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def auxDef_6612 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → aux_sym_5046 D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ AuxNs5727 M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ AuxNs2654 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    mvpolyDetComplexDef_2 (aux_sym_36 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def auxDef_1196 : Prop := complexDef_154 → auxDef_628 → auxDef_4329 → aux_sym_298.auxDef_11976 → aux_sym_298.auxDef_229 → aux_sym_10665.auxDef_10560 → aux_sym_10665.subalgebraComplexDef_3 → F.aux_sym_3085 → aux_sym_2832.aux_sym_5475.complexDef_17 → auxDef_11439 → detComplexAnalyticDef_4 → aux_sym_5197 → auxDef_1268 → aux_sym_8091 →
  AuxNs3713 → complexAnalyticEventuallyDef_7 → auxDef_3731 → AuxNs4880 → auxDef_6612
def auxDef_525 : Prop := aux_sym_2832.AuxNs5132 → aux_sym_2832.aux_sym_7288.auxDef_6 → aux_sym_9078.aux_sym_6091.aux_sym_8132 → aux_sym_2859.aux_sym_10335 → complexDef_655 → auxDef_6612 → AuxNs4880 → auxDef_7272 → ∀ S, aux_sym_7072 S

end aux_sym_6671.Z
