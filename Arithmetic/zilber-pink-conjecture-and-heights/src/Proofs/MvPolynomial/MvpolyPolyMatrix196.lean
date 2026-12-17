import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyMatrixLinIndep4
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665
open Matrix Complex Filter Topology Metric
open aux_sym_9078 (aux_sym_5591 ex)
open aux_sym_9078.aux_sym_5475 (AuxNs14 aux_sym_10288 matrixDef_329 aux_sym_1133 AuxNs1017)
open MvPolynomial

def auxDef_8270 {X κ : Type} [Fintype κ] {N : ℕ} (φ : (Fin N → ℂ) → X) (f : κ → X → ℂ) : Prop :=
  Function.Injective (fderiv ℂ (fun w : Fin (N + 1) → ℂ => fun i => (1 + w 0) * f i (φ (Fin.tail w))) 0)
structure SubmoduleComplexCompactStruct (X : Type) (N : ℕ) where
  R : ℕ → Submodule ℂ (X → ℂ)
  J : ℕ → Submodule ℂ (X → ℂ)
  ι : Type
  fin : Finite ι
  K : ι → Set (Fin N → ℂ)
  O : ι → Set (Fin N → ℂ)
  G : ι → Set (Fin N → ℂ)
  π : ι → (Fin N → ℂ) → X
  l : ι → (Fin N → ℂ) → ℂ
  r : ℕ
  t : Fin r → X → ℂ
  one : 1 ∈ R 0 ∧ ∀ i, t i ∈ R 1
  top : ∀ a, IsCompact (K a) ∧ IsOpen (O a) ∧ K a ⊆ O a ∧ O a ⊆ closure (G a) ∧ ∀ p ∈ G a, l a p ≠ 0
  ext : ∀ a j, ∀ f ∈ R j, ∃ F, AnalyticOnNhd ℂ F (O a) ∧ (∀ p ∈ O a ∩ G a, F p = l a p ^ j * f (π a p)) ∧
    (f ∈ J j → ∀ p ∈ O a \ G a, F p = 0)
  aux_sym_5928 : ∀ x, ∃ a, ∃ p ∈ K a ∩ G a, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ j, ∀ f ∈ R j, f x = μ ^ j * f (π a p)
  low : ∃ ε > 0, ∀ a, ∀ p ∈ K a ∩ G a, ε ≤ ‖l a p‖ * ‖fun i => t i (π a p)‖
structure AuxNs573 (X : Type) (N : ℕ) extends SubmoduleComplexCompactStruct X N where
  φ : X → (Fin N → ℂ) → X
  ne : Nonempty X
  mul : ∀ i j, J j ≤ R j ∧ ∀ f ∈ R i, (∀ g ∈ R j, f * g ∈ R (i + j) ∧ (f * g = 0 → f = 0 ∨ g = 0)) ∧ ∀ g ∈ J j, f * g ∈ J (i + j)
  loc : ∀ x, φ x 0 = x ∧ ∀ j, ∀ f ∈ R j, AnalyticAt ℂ (fun v => f (φ x v)) 0
  pt : ∀ x, (∃ j, ∃ χ ∈ J j, χ x ≠ 0) ∧ ∃ j, ∃ f : Fin (N + 1) → X → ℂ, 0 < j ∧ (∀ i, f i ∈ R j) ∧ auxDef_8270 (φ x) f
  wr : ∀ j (f : Fin (N + 1) → X → ℂ), (∀ i, f i ∈ R j) → ∃ e, ∃ w ∈ R e, ∀ x, w x ≠ 0 ↔ auxDef_8270 (φ x) f

def finrankComplexNormDef_2 : Prop := ∀ X N (A : SubmoduleComplexCompactStruct X N), ∃ C : ℕ, ∀ j, Module.Finite ℂ (A.R j) ∧ Module.finrank ℂ (A.R j) ≤ C * (j + 1) ^ N ∧
  ∀ f ∈ A.R j, ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B * ‖fun i => A.t i x‖ ^ j
def mvpolySubmoduleComplexDef_5 : Prop := ∀ (X : Type) (r : ℕ) (t : Fin r → X → ℂ), ∃ (m : ℕ) (η : Fin m → X → ℂ) (C : ℝ),
  (∀ i, η i ∈ Submodule.span ℂ (Set.range t)) ∧ (∀ x, ‖fun i => t i x‖ ≤ C * ‖fun i => η i x‖) ∧
    ∀ k (P : MvPolynomial (Fin m) ℂ), P.IsHomogeneous k → (∀ x, eval (fun i => η i x) P = 0) → P = 0
def mvpolyPolyIdealDef_24 : Prop := ∀ (κ : Type) [Fintype κ] (m : ℕ) (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ) (i : Fin m → κ) (j : κ)
  (C : ℝ) (e : ℕ), P.IsPrime → h ∉ P → (∀ Q, rename i Q ∈ P → Q = 0) →
    (∀ z ∈ zeroLocus ℂ P, eval z h ≠ 0 → ‖z j‖ ≤ C * ‖z ∘ i‖ ^ e) →
    ∃ Q : Polynomial (MvPolynomial (Fin m) ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P
def auxDef_1371 : Prop := aux_sym_9078.F.auxDef_10148 → mvpolyPolyIdealDef_24
def complexNormDef_16 : Prop := ∀ X N (A : AuxNs573 X N) (κ : Type) [Fintype κ] (b : κ → ℕ) (u : κ → X → ℂ) (c : κ) (j : ℕ) (κ' : Type) [Fintype κ']
  (i : κ' → κ), (∀ k, u k ∈ A.R (b k)) → u c ∈ A.J (b c) → 0 < j → (∀ k, b (i k) = j) →
    (∃ C : ℝ, ∀ x, ‖fun k => A.t k x‖ ^ j ≤ C * ‖fun k => u (i k) x‖) → (∀ x, u c x ≠ 0 → auxDef_8270 (A.φ x) (u ∘ i)) →
    let S := {z : κ → ℂ | ∃ (s : ℂ) (x : X), z = fun k => s ^ b k * u k x}
    (vanishingIdeal ℂ S).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ S), z c ≠ 0 → z ∈ S
def auxDef_986 : Prop := aux_sym_9078.mvpolyIdealComplexDef_48 → finrankComplexNormDef_2 → complexNormDef_16
def auxDef_3731 : Prop := ∀ X N (A : AuxNs573 X N), ∃ e, ∀ j, e ≤ j →
  A.R (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.R j ∧ A.J (j + 1) ≤ Submodule.span ℂ (Set.range A.t) * A.J j
def auxDef_11270 : Prop := finrankComplexNormDef_2 → mvpolySubmoduleComplexDef_5 → mvpolyPolyIdealDef_24 → complexNormDef_16 → auxDef_3731
def mvpolyComplexFinsetDef : Prop := ∀ X N (A : AuxNs573 X N), ∃ (e r : ℕ) (θ : X → Fin r → ℂ) (𝒯 : Finset (Finset (Fin r))), 0 < e ∧
  (∀ j f, f ∈ A.R (e * j) ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ x, f x = eval (θ x) P) ∧
  aux_sym_9078.F.AuxNs400 Set.univ θ 𝒯 ∧ (∀ T ∈ 𝒯, ∃ i, T = {i} ∧ (fun x => θ x i) ∈ A.J e) ∧ ∀ x, auxDef_8270 (A.φ x) fun i y => θ y i
def auxDef_6535 : Prop := finrankComplexNormDef_2 → complexNormDef_16 → auxDef_3731 → mvpolyComplexFinsetDef
def auxDef_4933 : Prop := ∀ (D : AuxStruct54) (M : ℕ) U y, 0 < M → 3 ∣ M → D.aux_sym_5787 U y → ∃ (k : ℕ) (A : SubmoduleComplexCompactStruct (D.aux_sym_179 U y) (D.aux_sym_5355 U y)), 0 < k ∧
  ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.AuxStruct153 M (k * j) f ∧ φ = fun x => f x.1) ∧
    (φ ∈ A.J j ↔ ∃ f, D.AuxStruct153 M (k * j) f ∧ (∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_9538 D (k * j) (aux_sym_120 D γ (k * j) f)) ∧ φ = fun x => f x.1)
def auxDef_6962 : Prop := auxDef_12687 → N.aux_sym_8136 → N.auxDef_11238 → N.auxDef_13518 → complexEventuallyNhdsDef_4 → F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_10759 → F.aux_sym_11004 → F.auxDef_3095 → auxDef_10560 → subalgebraComplexDef_3 → auxDef_6114 → aux_sym_4547 → auxDef_4933
def auxDef_9017 : Prop := F.aux_sym_3740 → subalgebraComplexDef_3 → aux_sym_4958 → auxDef_4933 → finrankComplexNormDef_2 → F.linIndepComplexCardDef
def auxDef_765 : Prop := auxDef_12687 → N.aux_sym_8136 → N.auxDef_11238 → F.aux_sym_3085 → F.aux_sym_3740 → aux_sym_298.auxDef_11976 → aux_sym_298.auxDef_229 → aux_sym_298.complexDef_385 → auxDef_10560 → subalgebraComplexDef_3 → aux_sym_4958 → auxDef_6114 → aux_sym_4547 → auxDef_9742 → auxDef_4933 →
  mvpolyComplexFinsetDef → auxDef_369

end aux_sym_6671.aux_sym_10665
