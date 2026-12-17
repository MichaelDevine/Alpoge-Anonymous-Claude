import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def AuxNs5657 {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure ConvexComplexStruct {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  fld_1737 : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  aux_sym_5420 : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, mvpolyComplexEventuallyDef_8 u a
def matrixSubmoduleComplexDef_5 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : AuxNs2909 g m} {v1 : complexDef_360 g}
def AuxNs4271.G (C : AuxNs4271 U v1) (v : complexDef_360 g) : AuxNs196 g ℂ := (C.μ v)⁻¹ • C.aux_sym_5986 v
structure AuxStruct28 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  complex_dist_fld_2 : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  aux_sym_5950 : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : AuxNs5657 (ball 0 ρ) a
  ne : Nonempty d1
  dist_fld_13 : ∀ p, AuxNs1017 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  aux_sym_9447 : ∀ j, AuxNs1017 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  dist_fld_12 : ∀ i j, AuxNs1017 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure AuxNs153 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : AuxNs2290 (d1 ⊕ d2) (m ⊕ aux_sym_8611 g × aux_sym_8611 g)
  σ : (d1 ⊕ d2 → ℂ) → complexDef_360 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  aux_sym_7426 : (d1 ⊕ d2 → ℂ) → AuxNs196 g ℂ
  aux_sym_8474 : ConvexComplexStruct a Δ D
  sub : Δ ⊆ ball 0 ρ
  aux_sym_8472 : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  complex_fld_6 : AnalyticOnNhd ℂ σ D
  complex_fld : AnalyticOnNhd ℂ ξ D
  aux_sym_8735 : matrixDef_329 ℂ aux_sym_7426 D
  fld_1247 : ∀ p, complexDef_202 D fun w => σ w p
  aux_sym_2835 : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, aux_sym_7206 (Q.P j) w (Sum.elim (ξ w) (fun e : aux_sym_8611 g × aux_sym_8611 g => aux_sym_7426 w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ aux_sym_7426 (a u) = C.G (α u)
structure AuxStruct121 (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends AuxNs153 C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → complexDef_360 g
  aux_sym_6307 : AnalyticOnNhd ℂ s D
  aux_sym_1312 : ∀ w ∈ D, s w ∈ C.W ∧ (aux_sym_7426 w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  aux_sym_5600 : ∀ u ∈ Δ, s (a u) = α u
def AuxStruct121.c {C : AuxNs4271 U v1} {α : ℂ → complexDef_360 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : AuxStruct121 C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : AuxNs196 g ℂ := X.aux_sym_7426 w * (C.G (X.s w))⁻¹
end

def aux_sym_3759 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, AuxNs1017 D a fun w => φ w k) →
    AuxNs1017 D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, AuxNs1017 D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, AuxNs1017 D a φ → AuxNs1017 D a ψ → AuxNs1017 D a (fun w => φ w + ψ w) ∧ AuxNs1017 D a (fun w => φ w * ψ w)) ∧
  (∀ φ, AuxNs1017 D a φ → (∀ w ∈ D, φ w ≠ 0) → AuxNs1017 D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → AuxNs1017 D a (fun w => MvPolynomial.eval (a w) h * φ w) → AuxNs1017 D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, AuxNs1017 D a fun w => ξ w k) →
    AuxNs1017 D a φ → AuxNs1017 D a fun w => aux_sym_7206 R (ξ w) (φ w)
def aux_sym_10678 : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → complexDef_202 D δ → mvpolyComplexEventuallyDef_8 u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → AuxNs5657 Δ a → ∀ u ∈ Δ, mvpolyComplexEventuallyDef_8 u a
def mvpolyPolyComplexDef_6 : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    AuxNs1017 W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, aux_sym_7206 R (x v) (φ v) = 0
def auxDef_1159 : Prop := complexAnalyticDerivDef_5 → mvpolyPolyComplexDef_6
def mvpolyPolyComplexDef_13 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ AuxNs1017 D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, aux_sym_7206 R (ξ w) (φ w) = 0) → AuxNs1017 D a φ
def auxDef_11126 : Prop := aux_sym_3759 → mvpolyPolyComplexDef_13
def complexFinsetDef_20 : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, AuxNs5657 D (fun w (i : s) => f w i.1) ∧
    ∀ j, AuxNs1017 D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), AuxNs5657 D a → ∃ s : Finset ι,
    AuxNs5657 D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, AuxNs1017 D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def mvpolyPolyComplexDef_3 : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : AuxNs2290 d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def aux_sym_7669 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → complexDef_202 D φ → complexDef_202 D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → AuxNs1017 D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def auxDef_7376 : Prop := aux_sym_3759 → mvpolyPolyComplexDef_3 → aux_sym_7669
def aux_sym_5841 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 g m) (α : ℂ → complexDef_360 g) (C : AuxNs4271 U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (aux_sym_6959 g ⊕ aux_sym_6959 g)) (t : Finset (aux_sym_8611 g × aux_sym_8611 g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), AuxStruct28 C α ρ a ∧
      mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def auxDef_12466 : Prop := aux_sym_10678 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → complexFinsetDef_20 → aux_sym_5841
def complexDef_286 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → Nonempty (AuxNs153 C α ρ a)
def auxDef_10598 : Prop := AuxNs195 → aux_sym_10678 → mvpolyPolyComplexDef_3 → complexDef_286
def complexDef_340 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → AuxNs153 C α ρ a → Nonempty (AuxStruct121 C α ρ a)
def auxDef_11691 : Prop := aux_sym_4540 → complexAnalyticDerivDef_5 → complexDef_340
def complexDerivDef_4 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : AuxNs2909 g m) (v1 : complexDef_360 g)
  (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), AuxStruct28 C α ρ a → ∀ X : AuxStruct121 C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.aux_sym_7426 w).toBlocks₁₂ = sym (X.σ w) * (X.aux_sym_7426 w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def auxDef_3551 : Prop := aux_sym_3759 → aux_sym_10678 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → aux_sym_7669 → complexDerivDef_4
def aux_sym_10289 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : AuxNs2909 g m) (v1 : complexDef_360 g) (C : AuxNs4271 U v1) (α : ℂ → complexDef_360 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : AuxStruct121 C α ρ a),
    matrixDef_329 ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, complexDef_202 X.D fun w => aux_sym_165 X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      aux_sym_165 X.c i w = aux_sym_1133 ℂ X.aux_sym_7426 w (Pi.single i 1) * (X.aux_sym_7426 w)⁻¹
def auxDef_981 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_3759 → mvpolyPolyComplexDef_6 → mvpolyPolyComplexDef_13 → aux_sym_7669 → aux_sym_10289
end aux_sym_9078.aux_sym_5475
