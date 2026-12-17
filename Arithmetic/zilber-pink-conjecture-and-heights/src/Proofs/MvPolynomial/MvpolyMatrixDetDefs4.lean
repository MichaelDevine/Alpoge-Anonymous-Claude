import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTraceDefs
import Proofs.MvPolynomial.MvpolyMatrixFinrank8
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure MvpolySubgroupComplexStruct2 (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + r) d e)) (Γ : Subgroup (aux_sym_5458 (g + r))) : Prop where
  aux_sym_5928 : MvpolySubgroupComplexStruct6 h S Γ
  conn : IsConnected S
  aux_sym_5410 : ∀ γ ∈ Γ, AuxNs3229 γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ aux_sym_10858 g r
  aux_sym_6938 : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ AuxNs14, ∀ i j, |(aux_sym_9323 (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def mvpolySubgroupComplexDef_20 {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 (g + r) d e)} {Γ : Subgroup (aux_sym_5458 (g + r))} (X : MvpolySubgroupComplexStruct h S Γ g r) : Prop :=
  (∀ x, X.pr x = aux_sym_1184 (aux_sym_358 (sym x)) ∧ X.v x = aux_sym_4028 (sym x) ∧ X.s₁ x = (aux_sym_9323 (sym x)).map re ∧ X.s₂ x = (aux_sym_9323 (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = aux_sym_8626 γ.1.1 ∧ aux_sym_345 γ.1.1 = aux_sym_175 (aux_sym_2041 ℚ (X.π γ)) (X.b γ) (X.c γ)
def aux_decl_547 (Γ : Subgroup (aux_sym_5458 (g + r))) (A : AuxNs196 (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → aux_sym_5458 (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, auxDef_2505 Y → A * Y - Y * A = ∑ i, c i • (aux_sym_345 (γ i).1 * Y * aux_sym_345 (γ i)⁻¹.1 - Y)
structure SubmoduleSubgroupStruct (B : Set (aux_sym_3628 (g + r))) (Γ : Subgroup (aux_sym_5458 (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  aux_sym_9307 : ∀ T ∈ B, aux_sym_2832.aux_sym_5787 𝔩 T ∧ B ⊆ aux_sym_2832.aux_sym_179 𝔩 T ∧ AuxNs458 𝔫 (aux_sym_358 T) ∧ ∀ T' ∈ B, aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 𝔫 (aux_sym_358 T)
  span : ∀ A ∈ 𝔩, aux_decl_547 Γ A
  shape : ∃ (v₀ : aux_sym_8656 g r ℚ) (s₀ : AuxNs4330 r ℚ) (B₁ : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r), s₀.IsSymm ∧ AuxNs2322 𝔫 B₁ L ∧
    aux_sym_8668 (aux_sym_175 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  aux_sym_3853 : ∀ a ∈ 𝔫, a ∈ aux_sym_2134 (𝔫 : Set (AuxNs196 g ℚ))
  aux_sym_940 : ∀ γ ∈ Γ, AuxNs3229 γ ∧ (∀ T ∈ B, aux_sym_47 γ.1 T ∈ B) ∧ aux_sym_8668 (aux_sym_345 (aux_sym_8626 γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, aux_sym_822 (aux_sym_358 T') - aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔪) → 𝔫 ≤ 𝔪
def aux_sym_584 {G : ℕ} (Γ : Subgroup (aux_sym_5458 G)) (𝒵 : Set (AuxNs196 G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (aux_sym_8611 G × aux_sym_8611 G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * aux_sym_2041 ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : AuxNs196 G ℂ) x.1 x.2) Φ
def AuxNs534 {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, complexDef_202 D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, aux_sym_1133 ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def aux_sym_4831 (γ : AuxNs196 g ℂ) (𝔫 : Lie g) : Prop := (∀ z : AuxNs196 g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * aux_sym_2832.toC z = aux_sym_2832.toC z * γ) ∧
  ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, γ * a * γ⁻¹ ∈ aux_sym_2832.aux_sym_13 𝔫
def complexDef_410 (𝔫 : Lie g) (c : AuxNs196 (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ aux_sym_4831 (aux_sym_8626 c) 𝔫
def aux_sym_10408 (𝔫 : Lie g) (A : AuxNs196 (g + r) ℂ) : Prop := ∃ a v S, aux_sym_2941 a ∧ S.IsSymm ∧ A = aux_sym_241 0 a v S ∧
  (∀ z : AuxNs196 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * aux_sym_2832.toC z = aux_sym_2832.toC z * a) ∧ ∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, a * b - b * a ∈ aux_sym_2832.aux_sym_13 𝔫
end

def auxDef_3621 : Prop := ∀ (g r : ℕ) (x : complexDef_360 (g + r)), sym x ∈ aux_sym_10858 g r → AnalyticAt ℂ (fun y => aux_sym_1184 (aux_sym_358 (sym y))) x ∧
  matrixDef_329 ℝ (fun y => aux_sym_4028 (sym y)) {x} ∧ matrixDef_329 ℝ (fun y => (aux_sym_9323 (sym y)).map re) {x} ∧ matrixDef_329 ℝ (fun y => (aux_sym_9323 (sym y)).map im) {x} ∧
  ∀ z, aux_sym_1133 ℝ (fun y => aux_sym_4028 (sym y)) x (I • z) = -(aux_sym_822 (aux_sym_358 (sym x)) * aux_sym_1133 ℝ (fun y => aux_sym_4028 (sym y)) x z) ∧
    aux_sym_1133 ℝ (fun y => (aux_sym_9323 (sym y)).map im) x (I • z) = aux_sym_1133 ℝ (fun y => (aux_sym_9323 (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4028 (sym x)) (aux_sym_1133 ℝ (fun y => aux_sym_4028 (sym y)) x z)
def auxDef_7363 : Prop := aux_sym_4540 → aux_sym_9513 → auxDef_3621
def auxDef_11598 : Prop := ∀ (g r : ℕ), ∀ T ∈ aux_sym_5808 (g + r),
  traceDef_9 (aux_sym_9137 (aux_sym_358 T)) (aux_sym_4028 T) (aux_sym_4028 T) ≤ -((aux_sym_822 T).toBlocks₁₂).trace
def mvpolyComplexDef_17 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + r) d e)) Γ,
  MvpolySubgroupComplexStruct2 h S Γ → ∃ X : MvpolySubgroupComplexStruct h S Γ g r, mvpolySubgroupComplexDef_20 X
def auxDef_2999 : Prop := AuxNs459 → auxDef_12460 → auxDef_13014 → complexAnalyticDef_5 → complexNormDef_22 → auxDef_3621 → auxDef_11598 → mvpolyComplexDef_17
def mvpolyComplexDef_3 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + r) d e)) Γ,
  MvpolySubgroupComplexStruct2 h S Γ → ∃ 𝔩 𝔫, SubmoduleSubgroupStruct ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def auxDef_9454 : Prop := AuxNs459 → aux_sym_11004 → auxDef_11792 → auxDef_12460 → auxDef_13014 → auxDef_11251 → auxDef_8349 → finrankComplexDef_5 → complexAnalyticDef_5 → auxDef_11167 → mvpolySubgroupComplexDef_18 → auxDef_1119 → mvpolySubgroupComplexDef_19 → mvpolyComplexDef_17 → aux_sym_4170 → aux_sym_10278 →
  auxDef_5261 → mvpolyComplexDef_3
def auxDef_2834 : Prop := ∀ (g r : ℕ) (B : Set (aux_sym_3628 (g + r))) Γ 𝔩 𝔫, SubmoduleSubgroupStruct B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ h_step_24355, B ⊆ aux_sym_2832.aux_sym_179 h_step_24355 T → 𝔩 ≤ h_step_24355
def auxDef_6077 : Prop := AuxNs459 → aux_sym_6390 → aux_sym_11004 → auxDef_11792 → auxDef_12460 → auxDef_11251 → auxDef_8349 → finrankComplexDef_5 → auxDef_2834
def complexDef_459 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : aux_sym_3628 (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + r) d e)) Γ, MvpolySubgroupComplexStruct2 h S Γ →
    (∃ aux_sym_6643 σ, ContinuousAt σ aux_sym_6643 ∧ ∀ᶠ w in 𝓝 aux_sym_6643, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ aux_sym_2832.aux_sym_179 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ aux_sym_2832.aux_sym_179 𝔩 T) ∧
  ∀ (α : ℂ → complexDef_360 (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ aux_sym_10858 g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ aux_sym_2832.aux_sym_179 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ aux_sym_2832.aux_sym_179 𝔩 T
def auxDef_4417 : Prop := aux_sym_8014 → auxDef_14008 → auxDef_11251 → auxDef_3621 → complexDef_459
def auxDef_12293 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → complexDef_360 (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ aux_sym_2832.aux_sym_179 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ aux_sym_5617 𝔩 (sym (α 0))
def auxDef_5495 : Prop := aux_sym_8014 → auxDef_11251 → auxDef_3621 → auxDef_12293
def auxDef_10392 : Prop := ∀ (g r : ℕ) (B : Set (aux_sym_3628 (g + r))) Γ 𝔩 𝔫, SubmoduleSubgroupStruct B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  AuxNs1940 4 (aux_sym_8626 γ.1) 1 ∨ AuxNs1940 4 (aux_sym_8626 γ.1) (-1) → aux_sym_4831 (aux_sym_8626 (aux_sym_2041 ℂ γ)) 𝔫
def auxDef_8386 : Prop := AuxNs459 → aux_sym_10759 → aux_sym_11004 → aux_sym_9078.aux_sym_2246 → auxDef_12460 → auxDef_13014 → auxDef_10392
def mvpolyMatrixDetDef_18 : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d (aux_sym_8611 G × aux_sym_8611 G))) Γ
  (aux_sym_5986 : complexDef_360 G → AuxNs196 G ℂ) (s : (d → ℂ) → complexDef_360 G) (aux_sym_7426 : (d → ℂ) → AuxNs196 G ℂ) (a : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → IsPreconnected S →
    (∀ p ∈ S, matrixDef_329 ℂ aux_sym_5986 {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ aux_sym_5986 (auxDef_2809 γ p.2.1) = ε • (aux_sym_2041 ℂ γ * aux_sym_5986 p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, AuxNs4489 (fun u => aux_sym_5986 (β u).2.1 i j) ∧ AuxNs4489 fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → matrixDef_329 ℂ aux_sym_7426 {a} → aux_sym_7426 a = aux_sym_5986 (s a) → (aux_sym_7426 a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : aux_sym_8611 G × aux_sym_8611 G => aux_sym_7426 w x.1 x.2) ∈ S) → AuxNs534 (fun w => aux_sym_7426 w * (aux_sym_5986 (s w))⁻¹) a →
    aux_sym_584 Γ ((fun p : aux_sym_953 G d (aux_sym_8611 G × aux_sym_8611 G) => ((of fun i j => p.2.2 (i, j)) * (aux_sym_5986 p.2.1).adjugate, (aux_sym_5986 p.2.1).det)) '' S)
def auxDef_10474 : Prop := aux_sym_4540 → aux_sym_3759 → auxDef_14008 → mvpolySubgroupComplexDef_11 → mvpolyMatrixDetDef_18
def subgroupComplexDef_9 : Prop := ∀ (g r : ℕ) (Γ : Subgroup (aux_sym_5458 (g + r))) 𝒵 (𝔫 : Lie g) τ, aux_sym_584 Γ 𝒵 → aux_sym_9078.aux_sym_5787 𝔫 τ →
  (∀ γ ∈ Γ, AuxNs3229 γ ∧ aux_sym_4831 (aux_sym_8626 (aux_sym_2041 ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → complexDef_410 𝔫 (z.2⁻¹ • z.1)
def auxDef_2863 : Prop := aux_sym_6390 → aux_sym_3740 → auxDef_12460 → subgroupComplexDef_9
def submoduleComplexEventuallyDef : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → AuxNs196 (g + r) ℂ) a,
  matrixDef_329 ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, complexDef_410 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a), aux_sym_10408 𝔫 A
def auxDef_6170 : Prop := aux_sym_4540 → aux_sym_9513 → auxDef_11792 → submoduleComplexEventuallyDef
def auxDef_11408 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (aux_sym_8656 g r ℂ)) (x : aux_sym_8656 g r ℂ), aux_sym_9078.aux_sym_5787 𝔫 τ →
  (∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ aux_sym_2832.aux_sym_13 𝔫, a * y = 0
def auxDef_10137 : Prop := AuxNs382 → aux_sym_3740 → auxDef_11408
def complexDef_16 : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : AuxNs196 g ℂ), aux_sym_9078.aux_sym_5787 𝔫 τ → aux_sym_2941 a →
  (∀ z : AuxNs196 g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * aux_sym_2832.toC z = aux_sym_2832.toC z * a) → (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, a * b - b * a ∈ aux_sym_2832.aux_sym_13 𝔫) →
    ∃ ζ, a - ζ ∈ aux_sym_2832.aux_sym_13 𝔫 ∧ aux_sym_2941 ζ ∧ ζ * aux_sym_267 (aux_sym_822 τ) = aux_sym_267 (aux_sym_822 τ) * ζ ∧ (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ aux_sym_2832.aux_sym_13 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def auxDef_6890 : Prop := aux_sym_6390 → aux_sym_3740 → complexDef_16
def auxDef_12923 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) (T : aux_sym_3628 (g + r))
  (H : Submodule ℂ (AuxNs196 (g + r) ℂ)), AuxNs2322 𝔫 B L → aux_sym_2832.aux_sym_5787 (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ aux_sym_2134 (𝔫 : Set (AuxNs196 g ℚ))) →
    matrixSubmoduleComplexDef_5 H → (∀ A ∈ H, aux_sym_10408 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (AuxNs196 (g + r) ℂ)) t a v S, aux_sym_2941 a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * aux_sym_241 t a v S - aux_sym_241 t a v S * x ∈ V) →
      aux_sym_2832.toC A * aux_sym_241 t a v S - aux_sym_241 t a v S * aux_sym_2832.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (aux_sym_2832.toC A) = ev T x
def auxDef_12948 : Prop := auxDef_11792 → auxDef_11251 → finrankComplexDef_5 → auxDef_11408 → complexDef_16 → auxDef_12923
def auxDef_6280 : Prop := ∀ (g r : ℕ) (B : Set (aux_sym_3628 (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (AuxNs196 (g + r) ℂ)), SubmoduleSubgroupStruct B Γ 𝔩 𝔫 →
  matrixSubmoduleComplexDef_5 H → (∀ γ ∈ Γ, complexDef_221 H (auxDef_13176 ℂ γ)) → (∀ A ∈ H, aux_sym_10408 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (aux_sym_2832.toC A) = ev T x
def auxDef_3709 : Prop := auxDef_11792 → auxDef_12460 → auxDef_11251 → auxDef_8349 → auxDef_12923 → auxDef_6280

end aux_sym_2832.aux_sym_5475
