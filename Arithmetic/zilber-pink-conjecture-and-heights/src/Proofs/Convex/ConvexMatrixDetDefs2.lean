import Proofs.Scheme.ConvexSchemeMvpoly

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix Complex aux_sym_6671 Filter Topology AuxNs6218
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ)
structure MatrixDetComplexStruct (k : ℕ) (χ : aux_sym_3583 n ℚ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, AuxNs564 D μ₀ μ B}
  wt : ∀ μ B, AuxNs564 D μ₀ μ B → ∀ g : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ aux_sym_8744 D.L D.w ℂ 2, ∀ μ B, AuxNs564 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * f B
  aux_sym_6938 : ∀ μ B, AuxNs564 D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def aux_sym_4913 : Set (aux_sym_3583 n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (aux_sym_3583 n ℚ)) (f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ),
  (∀ χ ∈ s, MatrixDetComplexStruct D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : aux_sym_3583 n ℂ) : aux_sym_5046 n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def aux_sym_2482.aux_decl_417 : aux_sym_2482 n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, aux_sym_8744] }
structure AuxNs79 {g : ℕ} (r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r) where
  ρ : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : aux_sym_3583 n ℂ → B.P r
  aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 ∧ ∀ A, A ∈ aux_sym_2832.aux_decl_215 g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  aux_sym_1028 : ∀ x, aux_sym_2832.auxDef_2505 (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -aux_sym_2832.aux_sym_237 g r ∧
    ∀ x ∈ aux_sym_8744 D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ aux_sym_8744 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ aux_sym_94 D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ aux_sym_135 x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    aux_sym_2832.aux_sym_8744 x.1 = (2 * I) • ∑ i, μ i • aux_sym_2832.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → aux_sym_3583 n ℚ) i => ∑ j, ρ (v j) (aux_sym_2832.aux_sym_7858 g r (.inl i)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ aux_sym_8744 D.L D.w ℚ 1} Set.univ
  aux_sym_5846 : ∀ s ∈ aux_sym_8744 D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
def AuxNs79.aux_sym_6587 (U : aux_sym_5898 n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = aux_sym_2832.aux_sym_8626 (e.ρ x) ∧ z = aux_sym_2902.aux_sym_297 B.e a (e.α *ᵥ x)})
def AuxNs79.subgroupDef_3 (M : ℕ) (Γ : Subgroup (aux_sym_5527 n)) : Prop := AuxNs326 D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ B.D.aux_sym_5807 M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * aux_sym_9078.aux_sym_345 β.1 = aux_sym_9078.aux_sym_345 β.1 * e.ρ x) ∧
  ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, (e.σ μ' ∈ aux_sym_1032 M {e.σ μ} ↔ Eqv D.aux_decl_417 Γ μ μ') ∧
    (e.σ μ' ∈ aux_sym_1032 M (aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def AuxNs1431 (Q : ∀ (n : ℕ), aux_sym_2482 n → aux_sym_3583 n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ aux_sym_8060 D → Q n D μ₀
def auxDef_9058 (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (g r : ℕ) (B : AuxNs6218 g) (𝔲 : aux_sym_2832.Sub r), AuxNs79 D μ₀ r B 𝔲 → Prop) : Prop :=
  AuxNs1431 fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def auxDef_13530 (Q : ∀ (n : ℕ) (D : aux_sym_2482 n) (_ : aux_sym_3583 n ℂ) (κ : Type) [Fintype κ], (aux_sym_3583 n ℂ → κ → ℂ) → Subgroup (aux_sym_5527 n) → Prop) : Prop :=
  complexDef_190 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : AuxNs79 D μ₀ r B 𝔲) Γ, μ₀ ∈ aux_sym_8060 D → e.subgroupDef_3 M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def auxDef_13631 : Prop := ∀ n (D : aux_sym_2482 n) J₀, AuxNs94 D J₀ → ∃ (D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ aux_sym_8744 D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ aux_sym_8744 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = aux_sym_4062 α *ᵥ J₀ ∧ Set.BijOn (aux_sym_4062 α).mulVec (connectedComponentIn {J | AuxNs94 D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | AuxNs94 D J} J₀, ∀ z ∈ aux_sym_8744 D.L D.w ℚ 0, α *ᵥ z = 0 → aux_sym_8218 z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (J - J₀) = 0
def auxDef_6233 : Prop := AuxNs1431 fun _ D μ₀ => ∃ g r, ∃ (B : AuxNs6218 g), ∃ 𝔲, Nonempty (AuxNs79 D μ₀ r B 𝔲)
def AuxNs3028 : Prop := auxDef_9058 fun _ D μ₀ g _ _ 𝔲 e => aux_sym_5355 (e.aux_sym_6587 ⊤) (e.σ μ₀) = aux_sym_3558 D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : aux_sym_5898 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ aux_sym_108 D μ₀ U, aux_sym_7570 (e.aux_sym_6587 U) (e.σ μ) ∧
    (D.u ≤ U → aux_sym_2832.aux_decl_215 g 𝔲 ≤ (e.aux_sym_6587 U).1) ∧ aux_sym_179 (e.aux_sym_6587 U) (e.σ μ) = e.σ '' aux_sym_108 D μ₀ U) ∧
  ∀ l, ∀ μ ∈ aux_sym_94 D μ₀, aux_sym_7570 l (e.σ μ) → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 → ∃ U : aux_sym_5898 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    aux_sym_108 D μ₀ U = {μ' ∈ aux_sym_94 D μ₀ | e.σ μ' ∈ aux_sym_179 l (e.σ μ)}
def auxDef_6503 : Prop := AuxNs1431 fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (aux_sym_3558 D μ₀)) ℂ) (Ω : Set (aux_sym_3583 (aux_sym_3558 D μ₀) ℂ)) (Φ : aux_sym_3583 (aux_sym_3558 D μ₀) ℂ → aux_sym_3583 n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (aux_sym_94 D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, AuxNs564 D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, AuxNs564 D μ₀ μ F → AuxNs564 D μ₀ μ' F → μ = μ'
def auxDef_11238 : Prop := AuxNs1431 fun n D μ₀ => (∀ a b, auxDef_4889 D μ₀ a → auxDef_4889 D μ₀ b → auxDef_4889 D μ₀ (a * b) ∧ auxDef_4889 D μ₀ a⁻¹) ∧
  (∀ μ ∈ aux_sym_94 D μ₀, (∀ s ∈ aux_sym_8744 D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ aux_sym_94 D μ₀) ∧
    (∃ a s, auxDef_4889 D μ₀ a ∧ s ∈ aux_sym_8744 D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', AuxNs326 D μ₀ Γ → AuxNs326 D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', AuxNs326 D μ₀ Λ ∧
    ∀ γ : aux_sym_5527 n, auxDef_4889 D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def auxDef_8653 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ, AuxNs326 D μ₀ Γ →
  (∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W ↔ aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W ∧ aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W) ∧
  ∀ μ ∈ aux_sym_94 D μ₀, ∀ T ⊆ aux_sym_94 D μ₀, T.Finite → μ ∉ aux_sym_2832.aux_decl_443 (Eqv D Γ) T → ∃ F ∈ aux_sym_4531 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def auxDef_14198 : Prop := auxDef_9058 fun _ _ _ _ _ _ _ e => aux_sym_9078.AuxNs1460 fun M => ∃ Γ, e.subgroupDef_3 M Γ
def auxDef_8021 : Prop := auxDef_13530 fun _ D μ₀ _ _ Θ _ => ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 Θ) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W
def auxDef_6583 : Prop := ∀ (G : aux_sym_298.AuxStruct92) (m : Type) [Fintype m] (U : aux_sym_298.AuxNs2909 G m) P (Λ : Subgroup (aux_sym_298.aux_sym_5458 G)) (φ : aux_sym_298.complexDef_360 G → ℂ), aux_sym_298.mvpolyIdealComplexDef_7 U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (aux_sym_298.auxDef_2809 γ v) = φ v) → aux_sym_298.AuxNs5212 U φ →
    ∃ U' : aux_sym_298.AuxNs2909 G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', aux_sym_298.mvpolyIdealComplexDef_7 U' P'
def auxDef_11117 : Prop := auxDef_13530 fun _ D μ₀ _ _ Θ Γ => ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 Θ) W
def auxDef_14252 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ S, AuxNs326 D μ₀ Γ → AuxNs5216 D μ₀ Γ S → aux_sym_9078.F.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) S
def auxDef_537 : Prop := auxDef_369 → auxDef_6380 → finrankDef_40 → iUnionDef_5 → auxDef_6233 → AuxNs3028 → auxDef_11238 → auxDef_8653 → auxDef_14198 → auxDef_8021 → auxDef_11117 → auxDef_14252 → (∀ S, schemeDef_63 S) → auxDef_4615
end AuxNs1671
