import Proofs.MvPolynomial.MvpolyMatrixSubmodule6
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal16

set_option autoImplicit false
noncomputable section
namespace AuxNs2240.aux_sym_995
open Filter Topology Metric MvPolynomial aux_sym_10583 IntermediateField

variable (S : aux_sym_10109 ℂ)
def aux_decl_194 : Set (S.ι → ℂ) := {x | S.aux_sym_7508 x ∧ x ≠ 0}
def AuxStruct114 (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (aux_decl_194 S) ∧ ∃ C : ℝ, ∀ x ∈ aux_decl_194 S, S.aux_sym_387 x ∈ aux_decl_194 S ∧ G (S.aux_sym_387 x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def aux_sym_9612 (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[aux_decl_194 S] χ z
def auxDef_607 : Prop := ∀ S : aux_sym_10109 ℂ, (∃ G, AuxStruct114 S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ aux_decl_194 S | eval x Δ ≠ 0} ∧ ∀ x ∈ aux_decl_194 S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ aux_sym_9612 S χ (x ∘ Sum.inl)
structure aux_sym_10258 (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  aux_sym_1319 : 0 < π ∧ AuxNs236 w A
  aux_sym_5811 : Differentiable ℂ ψ ∧ aux_sym_9612 S ψ 0 ∧ ∀ z, ψ z ∈ aux_decl_194 S ∧ S.aux_sym_387^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.aux_sym_387^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ aux_sym_9612 S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def aux_sym_10117 : Prop := ∀ S : aux_sym_10109 ℂ, ∀ h ∉ S.I, Nonempty (aux_sym_10258 S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : aux_sym_10258 S h) (G : (S.ι → ℂ) → ℝ)
def aux_sym_2217 : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.AuxNs194 y, ∃ b i, a = σ (y b i)}
structure aux_sym_9407 where
  ι : aux_sym_2217 y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  fld_1271 : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  aux_sym_7313 : aux_sym_79 (S.aux_sym_4578 y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.aux_sym_4578 y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  aux_sym_5928 : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ aux_decl_194 S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → aux_sym_9612 S l.ψ z)) ∧ W ∩ aux_decl_194 S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.aux_sym_5811.2.2 z).1⟩ : aux_decl_194 S)) (Subtype.val ⁻¹' W)
def AuxNs366 (P : ∀ (S : aux_sym_10109 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : aux_sym_10109 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.aux_sym_9507 Ω → S.auxDef_4875 y → P S Ω y
def AuxNs3713 : Prop := AuxNs366 fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : aux_sym_10258 S (h * g), ∃ l' : aux_sym_10258 S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (aux_sym_9407 y l')
variable {y l} (e : aux_sym_9407 y l)
def aux_sym_9860 (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def AuxStruct26 : Set (Equiv.Perm (E S.n)) := {k | aux_sym_9860 G e Set.univ k ∧ aux_sym_9860 G e Set.univ k.symm}
def AuxNs49 : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ AuxStruct26 G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def auxDef_9058 (P : ∀ {S : aux_sym_10109 ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : aux_sym_10258 S h},
    ((S.ι → ℂ) → ℝ) → aux_sym_9407 y l → Prop) : Prop :=
  AuxNs366 fun S _ _ _ y => ∀ h (l : aux_sym_10258 S h) G (e : aux_sym_9407 y l), AuxStruct114 S G → P G e
def auxDef_3028 : Prop := auxDef_9058 fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, aux_sym_9860 G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ AuxStruct26 G e, k 0 = 0 → aux_sym_7418 l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ AuxStruct26 G e, ∃ k₀ ∈ AuxStruct26 G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ aux_sym_7418 l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def auxDef_2037 : Prop := auxDef_9058 fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, aux_sym_9860 G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ AuxNs49 G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def auxDef_13518 : Prop := auxDef_9058 fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.AuxNs194 y, ∃ τ ∈ T, τ ∈ S.AuxNs194 y ∧ ∃ k ∈ AuxNs49 G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def auxDef_10148 : Prop := AuxNs366 fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.aux_sym_4578 y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.AuxNs194 y
def auxDef_14132 : Prop := auxDef_607 → aux_sym_10117 → AuxNs3713 → auxDef_3028 → auxDef_2037 → auxDef_13518 → auxDef_10148
def auxDef_6581 : Prop := AuxNs366 fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.aux_sym_4578 y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.AuxNs194 y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ aux_sym_138 (y 0) ⊆ F' ∧
  0 < (adjoin (S.aux_sym_4578 y) (aux_sym_138 (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.aux_sym_4578 y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (aux_sym_79 (S.aux_sym_4578 y) (aux_sym_138 (y 0)) ≠ 0 → ∃ a ∈ aux_sym_138 (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def auxDef_12563 : Prop := auxDef_607 → aux_sym_10117 → AuxNs3713 → auxDef_3028 → matrixSubmoduleSubgroupDef_2 → auxDef_10148 → auxDef_6581

end AuxNs2240.aux_sym_995
