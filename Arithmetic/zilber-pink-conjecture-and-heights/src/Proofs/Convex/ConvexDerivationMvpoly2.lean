import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix7
import Proofs.Scheme.SchemeDerivationMvpoly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def mvpolyPolySubfieldDef (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def subfieldComplexDef_8 (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ mvpolyPolySubfieldDef K P ∧ aux_sym_7206 P a y = 0
def subfieldComplexAnalyticDef [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ mvpolyPolySubfieldDef K P ∧ ∀ᶠ w in 𝓝 a, aux_sym_7206 P w (ψ w) = 0
def aux_sym_9784 {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure ConvexDetComplexStruct {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : AuxNs2909 G m) (aux_sym_5986 : complexDef_360 G → AuxNs196 G ℂ)
    (Q : AuxNs2290 d (m ⊕ aux_sym_8611 G × aux_sym_8611 G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → complexDef_360 G) (aux_sym_7426 : (d → ℂ) → AuxNs196 G ℂ)
    (A : AuxNs196 G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  aux_sym_5420 : AnalyticOnNhd ℂ s D ∧ matrixDef_329 ℂ aux_sym_7426 D
  aux_sym_3958 : ∀ w ∈ D, aux_sym_9970 U Q w (s w, fun x : aux_sym_8611 G × aux_sym_8611 G => aux_sym_7426 w x.1 x.2) ∧ (aux_sym_7426 w).det ≠ 0
  one : A * aux_sym_7426 a = aux_sym_5986 (s a)
end

def mvpolyComplexDef_6 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), MvpolySubgroupComplexStruct6 h S Γ → MvpolySubgroupComplexStruct6 h ((fun p : aux_sym_953 G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def auxDef_11421 : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : AuxNs2909 (g + r) m) v1
  (C : AuxNs4271 U v1) Q (D : Set (d → ℂ)) a s aux_sym_7426 A, aux_sym_9311 U → aux_sym_142 U C → ConvexDetComplexStruct U C.aux_sym_5986 Q D a s aux_sym_7426 A →
    let c := fun w => A * aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)
    AuxNs534 c a → matrixSubmoduleComplexDef_5 H → (∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ H) →
    ∃ (S : Set (aux_sym_953 (g + r) d (aux_sym_8611 (g + r) × aux_sym_8611 (g + r)))) (Γ : Subgroup (aux_sym_5458 (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      MvpolySubgroupComplexStruct2 Q.h S Γ ∧ SubmoduleSubgroupStruct ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : aux_sym_8611 (g + r) × aux_sym_8611 (g + r) => (A * aux_sym_7426 w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (aux_sym_3628 (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → aux_sym_2832.aux_sym_5355 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def auxDef_1234 : Prop := aux_sym_4540 → aux_sym_9078.aux_sym_5475.AuxNs335 → aux_sym_9078.aux_sym_5475.auxDef_11752 → aux_sym_7296 → aux_sym_9078.aux_sym_5475.AuxNs475 → mvpolyComplexDef_6 → auxDef_692 → mvpolyComplexDef_3 → auxDef_10392 → mvpolyMatrixDetDef_18 → subgroupComplexDef_9 → submoduleComplexEventuallyDef → auxDef_6280 → auxDef_11421
def auxDef_12407 : Prop := aux_sym_10678 → aux_sym_5841 → complexDef_286 → complexDef_340 → complexDerivDef_4 → aux_sym_10289 → aux_sym_9078.aux_sym_5475.aux_sym_10729 → complexDef_538 → complexSumDef_40 → auxDef_2417 → complexDef_459 → auxDef_7488 → auxDef_11421 → complexDistDef_20
def mvpolyIdealSubgroupDef : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : AuxNs2290 (Fin n) (m ⊕ Empty))
    (S : Set (aux_sym_953 G (Fin n) Empty)) (Γ : Subgroup (aux_sym_5458 G)), Γ ≤ U.Γ ∧ MvpolySubgroupComplexStruct6 Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, aux_sym_9970 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def auxDef_9882 : Prop := complexFinsetDef_20 → mvpolyPolyComplexDef_3 → aux_sym_9078.aux_sym_5475.AuxNs335 → aux_sym_9078.aux_sym_5475.auxDef_11752 → auxDef_14008 → aux_sym_5369 → aux_sym_10335 → aux_sym_4995 → mvpolyIdealSubgroupDef
def auxDef_12664 : Prop := auxDef_1748 → finrankComplexIInfDef → aux_sym_7922 → aux_sym_5538 → complexAnalyticDef_5 → mvpolyIdealComplexDef_47 → complexDerivOptionDef → auxDef_692 → mvpolyIdealSubgroupDef → mvpolyComplexDef_3 → auxDef_2834 → complexSumDef_7

def auxDef_9013 : Prop := aux_sym_7922 → aux_sym_3759 → complexDef_17 → mvpolyIdealComplexDef_47 → auxDef_63 → complexDerivOptionDef → complexDerivDef_11 → complexOptionDef_9 → auxDef_9550 → complexDef_390

def complexDef_104 : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ mvpolyPolySubfieldDef K (P j)) → ∃ Q : AuxNs2290 d ι, Over K Q.h ∧ ∀ j, mvpolyPolySubfieldDef K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, mvpolyPolySubfieldDef K u ∧ mvpolyPolySubfieldDef K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def aux_sym_6374 : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ subfieldComplexAnalyticDef K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def auxDef_6420 : Prop := complexDef_104 → aux_sym_6374
def subfieldComplexDef_9 : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ subfieldComplexDef_10 K x₁ + subfieldComplexDef_10 K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → subfieldComplexDef_8 K (a ∘ .inl) t) ∧ ∀ k, subfieldComplexDef_8 K a (y k)
def mvpolyPolySubfieldDef_2 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    mvpolyPolySubfieldDef K P → (∀ᶠ y in 𝓝 v, aux_sym_7206 P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def auxDef_10604 : Prop := complexAnalyticDerivDef_5 → mvpolyPolySubfieldDef_2
def complexAnalyticDerivDef_11 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) (f : aux_sym_6959 G → m), AuxNs163 U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : complexDef_360 G → complexDef_360 G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def auxDef_3672 : Prop := complexAnalyticDef_5 → complexAnalyticDerivDef_5 → complexAnalyticDerivDef_11
def matrixSubfieldComplexDef : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, subfieldComplexAnalyticDef K a fun w => ω i w p q) → ∃ s μ, aux_sym_9784 ω a s μ ∧ ∀ i k, subfieldComplexAnalyticDef K a (μ i k)
def auxDef_5173 : Prop := aux_sym_6374 → matrixSubfieldComplexDef
def aux_sym_5599 : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, subfieldComplexAnalyticDef K a fun w => ξ l w i) →
    (∀ ψ, subfieldComplexAnalyticDef K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, complexDef_202 D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def auxDef_5453 : Prop := aux_sym_6374 → aux_sym_5599
def auxDef_191 : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    matrixDef_329 ℂ c {a} → (c a).det ≠ 0 → aux_sym_9784 (aux_sym_165 c) a s μ → (∀ i k, subfieldComplexAnalyticDef K a (μ i k)) →
    (∀ j, aux_sym_1133 ℂ c a (fun i => D j (a i)) = 0) → AuxNs534 c a
def auxDef_10593 : Prop := aux_sym_4540 → aux_sym_6374 → aux_sym_5599 → auxDef_191
def complexDef_407 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → matrixDef_329 ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, complexDef_202 D' fun w => aux_sym_165 c i w p q) → aux_sym_9784 (aux_sym_165 c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → AuxNs534 c a → matrixSubmoduleComplexDef_5 (Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)) ∧
      ∀ w ∈ D, ∀ j, aux_sym_165 c j w ∈ Submodule.span ℂ (Set.range fun i => aux_sym_165 c i a)
def auxDef_13154 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_3759 → complexDef_319 → complexDef_407
def detFinrankSubmoduleDef : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : aux_sym_3628 G) (ω : d1 ⊕ d2 → AuxNs196 G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (aux_sym_3628 G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : aux_sym_3628 G) (A y x : AuxNs196 G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def derivationMvpolyDetDef_3 : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : AuxNs2909 G m) v1 (C : AuxNs4271 U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : complexDef_360 G)
  (y : AuxNs196 G ℂ), ∀ v ∈ U.Ω, AuxNs163 U → aux_sym_142 U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → mvpolyIdealComplexDef_7 U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, subfieldComplexDef_8 K (a ∘ .inl) (σ p)) → (∀ j, subfieldComplexDef_8 K (a ∘ .inl) (U.x v j)) →
    (∀ i j, subfieldComplexDef_8 K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s aux_sym_7426, ConvexDetComplexStruct U C.aux_sym_5986 Q D a s aux_sym_7426 (C.aux_sym_5986 v * y⁻¹) ∧ s a = v ∧ aux_sym_7426 a = y ∧ (∀ j, mvpolyPolySubfieldDef K (Q.P j)) ∧
      (∀ j, subfieldComplexAnalyticDef K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, subfieldComplexAnalyticDef K a fun w => aux_sym_165 (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (aux_sym_165 (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        aux_sym_1133 ℂ (fun w => aux_sym_7426 w * (C.aux_sym_5986 (s w))⁻¹) a (fun i => δ (a i)) = 0
def auxDef_4320 : Prop := aux_sym_4540 → aux_sym_9513 → aux_sym_9078.aux_sym_5475.AuxNs195 → aux_sym_7669 → complexDef_538 → complexDef_104 → aux_sym_6374 → complexAnalyticDerivDef_11 → derivationMvpolyDetDef_3
def auxDef_6168 : Prop := AuxNs459 → aux_sym_11004 → auxDef_12460 → finrankComplexIInfDef → auxDef_8349 → auxDef_2417 → complexEventuallyNhdsDef_8 → auxDef_1437 → auxDef_1748 → aux_sym_7922 → aux_sym_3759 → complexDef_459 → auxDef_12293 → auxDef_2834 → auxDef_7488 → auxDef_11421 →
  aux_sym_6374 → subfieldComplexDef_9 → mvpolyPolySubfieldDef_2 → matrixSubfieldComplexDef → auxDef_191 → complexDef_407 → detFinrankSubmoduleDef → derivationMvpolyDetDef_3 → auxDef_2462

end aux_sym_2832.aux_sym_5475
