import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDetDefs4
import Proofs.MvPolynomial.MvpolyMatrixDet114
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def aux_sym_9390 (U : AuxNs2909 G m) (β : ℂ → complexDef_360 G) : Prop := AnalyticOnNhd ℂ β AuxNs14 ∧ Set.MapsTo β AuxNs14 U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ AuxNs14, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def AuxNs5212 (U : AuxNs2909 G m) (φ : complexDef_360 G → ℂ) : Prop := ∀ β, aux_sym_9390 U β → AuxNs4489 fun u => φ (β u)
def mvpolyIdealComplexDef_7 (U : AuxNs2909 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def AuxNs163 (U : AuxNs2909 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = auxDef_2809 γ v
structure aux_sym_9311 (U : AuxNs2909 (g + r) m) : Prop where
  aux_sym_5410 : ∀ γ ∈ U.Γ, AuxNs3229 γ ∧ (AuxNs1940 4 (aux_sym_8626 γ.1) 1 ∨ AuxNs1940 4 (aux_sym_8626 γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ aux_sym_10858 g r
  aux_sym_6938 : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(aux_sym_9323 (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : AuxNs163 U
  conn : IsPreconnected U.Ω
structure aux_sym_142 (U : AuxNs2909 G m) {v1 : complexDef_360 G} (C : AuxNs4271 U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.aux_sym_5986 (auxDef_2809 γ v) = ε • (aux_sym_2041 ℂ γ * C.aux_sym_5986 v)
  aux_sym_939 : ∀ i j, AuxNs5212 U fun v => C.aux_sym_5986 v i j
  aux_sym_1184 : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def aux_sym_7695 (g r : ℕ) : Set (complexDef_360 (g + r)) := {v | sym v ∈ aux_sym_10858 g r}
def normExpDef_8 (v : complexDef_360 (g + r)) (X : ℝ) : Prop := aux_sym_9078.aux_sym_5475.aux_sym_1601 (aux_sym_1184 (aux_sym_358 (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(aux_sym_9323 (sym v) i j).im| ≤ X
def complexNormDef_14 (F : complexDef_360 (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (aux_sym_7695 g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ aux_sym_7695 g r, ∀ X : ℝ, 1 ≤ X → normExpDef_8 v X → ‖F v‖ ≤ C * X ^ n
def complexFinsetProdDef_5 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def aux_sym_8103 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.aux_sym_138 θ c₀ T)
def aux_sym_6058 {M : ℕ} (𝒯 : Finset (Finset (aux_sym_6119 g M))) (𝒰 : Finset (aux_sym_3063 g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def finsetOptionDef_17 {M : ℕ} (U : AuxNs2909 (g + r) (Option (aux_sym_3063 g r M))) (c₀ : aux_sym_3063 g r M) (𝒰 : Finset (aux_sym_3063 g r M)) : Prop :=
  U.Γ = aux_sym_5353 g r M ∧ U.Ω = sym ⁻¹' complexFinsetProdDef_5 (aux_sym_10858 g r) (co M) 𝒰 ∧ U.x = fun v => aux_sym_8103 (co M) c₀ 𝒰 (sym v)
structure AuxStruct68 (g r M L : ℕ) (c₀ : aux_sym_3063 g r M) where
  n : ℕ
  U : AuxNs2909 (g + r) (Fin n)
  v1 : complexDef_360 (g + r)
  C : AuxNs4271 U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : aux_sym_3063 g r M → Fin n
  mu : aux_sym_9311 U
  full : aux_sym_142 U C
  aux_sym_1794 : mvpolyIdealComplexDef_7 U P
  aux_sym_9676 : U.Γ = aux_sym_5353 g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.aux_sym_138 (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def auxDef_692 : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : AuxNs2909 G m) (Q : AuxNs2290 d (m ⊕ e))
  (S : Set (aux_sym_953 G d e)) β, (∀ p ∈ S, aux_sym_9970 U Q p.1 p.2) → Lift Q.h S β →
    aux_sym_9390 U (fun u => (β u).2.1) ∧ ∀ j, AuxNs4489 fun u => (β u).2.2 j
def convexComplexDef : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def mvpolyIdealComplexDef_47 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.aux_sym_4243 θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ complexFinsetProdDef_5 X θ 𝒰 ∧ MvPolynomial.eval (aux_sym_8103 θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, aux_sym_5591 (θ T) x) →
    ∀ W, F.auxDef_14139 X (F.aux_sym_4243 θ) W → (W ∩ complexFinsetProdDef_5 X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ aux_sym_8103 θ c₀ 𝒰 '' complexFinsetProdDef_5 X θ 𝒰 ∧
      ∀ T ∈ complexFinsetProdDef_5 X θ 𝒰, (aux_sym_8103 θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def auxDef_63 : Prop := ∀ g r : ℕ, IsOpen (aux_sym_7695 g r) ∧ Convex ℝ (aux_sym_7695 g r) ∧ ∃ 𝓗 : Subalgebra ℂ (complexDef_360 (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ complexNormDef_14 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : complexDef_360 g → ℂ, AuxNs4783 F → (fun v => F (aux_sym_1184 (aux_sym_358 (sym v)))) ∈ 𝓗
def auxDef_3056 : Prop := aux_sym_8014 → aux_sym_2832.aux_sym_10729 → auxDef_63
def complexDerivOptionDef : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → (∀ c₀, ∀ v ∈ aux_sym_7695 g r, co M (sym v) c₀ ≠ 0 → ∃ f : aux_sym_6959 (g + r) → aux_sym_3063 g r M,
    Function.Injective (fderiv ℂ (fun y p => F.aux_sym_138 (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, aux_sym_6058 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : AuxNs2909 (g + r) (Option (aux_sym_3063 g r M)), finsetOptionDef_17 U c₀ 𝒰 ∧ aux_sym_9311 U ∧ (U.Ω.Nonempty → ∃ P, mvpolyIdealComplexDef_7 U P)
def auxDef_5327 : Prop := AuxNs459 → auxDef_12460 → auxDef_13014 → auxDef_11251 → finrankComplexIInfDef → complexAnalyticDef_5 → aux_sym_7922 → aux_sym_5538 → convexComplexDef → mvpolyIdealComplexDef_47 → auxDef_63 → complexDerivOptionDef
def normDef_12 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ aux_sym_7103 g, ∀ X : ℝ, 1 ≤ X → aux_sym_9078.aux_sym_5475.aux_sym_1601 v X →
  ‖aux_sym_9136 M (sym v)‖⁻¹ ≤ C * X ^ n
def auxDef_13496 : Prop := aux_sym_9078.aux_sym_10 → aux_sym_2033 → complexAnalyticDef_5 → normDef_12
def auxDef_10099 : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 (g + r) m), aux_sym_9311 U → ∀ β, aux_sym_9390 U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → normExpDef_8 (β u) (C * Real.exp (C * u.im))
def auxDef_1841 : Prop := auxDef_13014 → complexNormDef_22 → auxDef_10099
def complexDerivDef_11 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) P (f : aux_sym_6959 G → m), mvpolyIdealComplexDef_7 U P → IsPreconnected U.Ω →
  (∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v) → AuxNs5212 U φ → AuxNs1017 U.Ω (fun v p => U.x v (f p)) φ
def auxDef_8724 : Prop := complexFinsetDef_20 → mvpolyPolyComplexDef_3 → complexAnalyticDerivDef_5 → aux_sym_9078.aux_sym_5475.AuxNs335 → aux_sym_5369 → aux_sym_4354 → aux_sym_10335 → auxDef_692 → mvpolySubgroupComplexDef_11 → complexDerivDef_11
def subalgebraComplexDerivDef_3 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ 𝒰, aux_sym_6058 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : AuxNs2909 (g + r) (Option (aux_sym_3063 g r M)),
  finsetOptionDef_17 U c₀ 𝒰 → aux_sym_9311 U → ∃ 𝓜 : Subalgebra ℂ (complexDef_360 (g + r) → ℂ), (∀ F, complexNormDef_14 F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, AuxNs5212 U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : aux_sym_6959 (g + r) → aux_sym_3063 g r M), mvpolyIdealComplexDef_7 U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → AuxNs5851 U (fun p => some (f p)) 𝓜
def auxDef_5422 : Prop := aux_sym_2832.aux_sym_10729 → convexComplexDef → auxDef_63 → normDef_12 → auxDef_10099 → complexDerivDef_11 → subalgebraComplexDerivDef_3
def auxDef_802 : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ aux_sym_7103 g, ∃ y : Fin g → aux_sym_6119 g M,
    (of fun j a => aux_sym_10000 (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : aux_sym_5458 g) (ε : ℤ), ε = 1 ∨ ε = -1 → AuxNs1940 (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ aux_sym_7103 g, ∀ c₀ c : aux_sym_6119 g M,
    aux_sym_9136 M (sym v) c₀ • aux_sym_10000 (sym (auxDef_2809 γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * aux_sym_9136 M (sym (auxDef_2809 γ v)) c₀) • (den γ.1 (sym v) *ᵥ aux_sym_10000 (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def auxDef_8761 : Prop := auxDef_11671 → matrixComplexAnalyticDef_3 → auxDef_8528 → auxDef_6462 → auxDef_802
def aux_sym_3730 {g r : ℕ} (M : ℕ) (c₀ : aux_sym_6119 g M) (y : Fin g → aux_sym_6119 g M) (c : Fin r → aux_sym_6119 g M) (v : complexDef_360 (g + r)) : aux_sym_3628 (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => aux_sym_10000 (aux_sym_358 (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / aux_sym_9136 M (aux_sym_358 (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.aux_sym_138 (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (aux_sym_1184 (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def aux_sym_6474 : Prop := ∀ g r M L c 𝒯, aux_sym_8606 g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → aux_sym_6119 g M),
  (∀ γ ∈ aux_sym_5353 g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ aux_sym_7695 g r, aux_sym_9136 M (aux_sym_358 (sym v)) c₀ ≠ 0 →
    aux_sym_3730 M c₀ y k (auxDef_2809 γ v) = ε • (den γ.1 (sym v) * aux_sym_3730 M c₀ y k v)) ∧
  (∀ v ∈ aux_sym_7695 g r, aux_sym_9136 M (aux_sym_358 (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => aux_sym_10000 (aux_sym_358 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (aux_sym_3730 M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ aux_sym_5353 g r L, ∀ v ∈ aux_sym_7695 g r,
    aux_sym_9136 M (aux_sym_358 (sym (auxDef_2809 γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * aux_sym_9136 M (aux_sym_358 (sym v)) c₀ ^ (2 * n)
def auxDef_6632 : Prop := AuxNs459 → auxDef_12460 → auxDef_13014 → complexAnalyticDef_5 → detComplexDerivDef_6 → aux_sym_2832.aux_sym_10729 → aux_sym_7922 → auxDef_63 → auxDef_802 → aux_sym_6474
def detComplexDerivDef_10 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) (f : aux_sym_6959 G → m) 𝓜, AuxNs5851 U f 𝓜 →
  ∀ (W : complexDef_360 G → aux_sym_3628 G) (ι : complexDef_360 G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (auxDef_2809 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (auxDef_2809 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (auxDef_2809 γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : AuxNs4271 U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.aux_sym_5986 v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (auxDef_2809 γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.aux_sym_5986 (auxDef_2809 γ v) = ε • (aux_sym_2041 ℂ γ * C.aux_sym_5986 v)
def auxDef_12665 : Prop := complexAnalyticDef_5 → detComplexDerivDef_6 → aux_sym_3759 → detComplexDerivDef_10
def complexOptionDef_9 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : AuxNs2909 G m) (δ : complexDef_360 G → ℂ) (ψ : complexDef_360 G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (auxDef_2809 γ v) = δ v ∧ ψ (auxDef_2809 γ v) = ψ v) →
    ∃ U' : AuxNs2909 G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def complexDef_17 : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def complexDef_612 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) v1 (C : AuxNs4271 U v1) (δ : complexDef_360 G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → AuxNs1017 C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (auxDef_2809 γ v) = δ v ∧ ∀ k, C.B k (auxDef_2809 γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : AuxNs2909 G (Fin n)) (C' : AuxNs4271 U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.aux_sym_5986 = C.aux_sym_5986 ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def auxDef_3306 : Prop := aux_sym_3759 → complexOptionDef_9 → complexDef_612
def auxDef_9550 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : AuxNs2909 G m) (f : aux_sym_6959 G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, mvpolyIdealComplexDef_7 U P
def auxDef_3624 : Prop := mvpolyIdealComplexDef_48 → complexAnalyticDerivDef_5 → aux_sym_4354 → auxDef_9550
def auxDef_7488 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (c₀ : aux_sym_3063 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (AuxStruct68 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ aux_sym_7695 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def auxDef_7845 : Prop := auxDef_1748 → aux_sym_2832.aux_sym_10729 → aux_sym_7922 → complexDef_634 → auxDef_63 → complexDerivOptionDef → subalgebraComplexDerivDef_3 → auxDef_802 → aux_sym_6474 → detComplexDerivDef_10 → complexDef_612 → auxDef_9550 → auxDef_7488

end aux_sym_2832.aux_sym_5475
