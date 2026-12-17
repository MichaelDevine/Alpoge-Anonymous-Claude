import Proofs.Matrix.MatrixDetTraceDefs
import Proofs.Scheme.SchemeIntermediateFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)

abbrev aux_sym_3583 (n : ℕ) (R : Type) := Fin n → R
abbrev aux_sym_5046 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev aux_sym_5898 (n : ℕ) := Submodule ℚ (aux_sym_3583 n ℚ)
abbrev aux_sym_5527 (n : ℕ) := GL (Fin n) ℤ
structure AuxStruct54 where
  n : ℕ
  L : MatrixSumStruct n
  y₀ : aux_sym_3583 n ℝ
  mem : y₀ ∈ aux_sym_8060 L
section
variable {n n' : ℕ}
def aux_sym_8218 (x : aux_sym_3583 n ℚ) : aux_sym_3583 n ℝ := fun i => x i
def aux_sym_7755 (x : aux_sym_3583 n ℤ) : aux_sym_3583 n ℚ := fun i => x i
def aux_sym_135 (y : aux_sym_3583 n ℝ) : aux_sym_3583 n ℂ := fun i => y i
def aux_sym_4713 (U : aux_sym_5898 n) : Submodule ℝ (aux_sym_3583 n ℝ) := Submodule.span ℝ (aux_sym_8218 '' (U : Set (aux_sym_3583 n ℚ)))
def aux_sym_2711 (N : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
def aux_sym_1032 (Γ : Subgroup (aux_sym_5527 n)) (S : Set (aux_sym_3583 n ℝ)) : Set (aux_sym_3583 n ℝ) := {y | ∃ γ ∈ Γ, ∃ y' ∈ S, y = aux_sym_47 γ y'}
def aux_sym_5838 (u₁ : ℕ → aux_sym_5046 n ℤ) (aux_sym_2424 : ℕ → aux_sym_5046 n' ℤ) (α β : Matrix (Fin n') (Fin n) ℚ) : Prop :=
  ∃ (d : ℕ) (A B : Matrix (Fin n') (Fin n) ℤ), 0 < d ∧ A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α ∧
    B.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β ∧ ∀ N, 0 < N → aux_sym_2711 N (aux_sym_2424 N * A) (B * u₁ N)
def AuxNs339 (u : ℕ → aux_sym_5046 n ℤ) (U U' : aux_sym_5898 n) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ a, aux_sym_7755 a ∈ U → ∃ b, aux_sym_7755 b ∈ U' ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i
end

namespace AuxStruct54
variable (D : AuxStruct54)
abbrev X : Set (aux_sym_3583 D.n ℝ) := aux_sym_94 D.L D.y₀
def Sub (U : aux_sym_5898 D.n) : Prop := ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ U
def aux_sym_5787 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ ∀ x ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U
def aux_sym_7570 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := y ∈ D.X ∧ D.Sub U ∧ y ∈ aux_sym_4713 U
def aux_sym_179 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Set (aux_sym_3583 D.n ℝ) := {y' ∈ D.X | y' - y ∈ aux_sym_4713 U}
def pp (y : aux_sym_3583 D.n ℝ) : Submodule ℝ (aux_sym_3583 D.n ℝ) := LinearMap.range (ad D.L ℝ y).mulVecLin
def aux_sym_5355 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : ℕ := Module.finrank ℝ ↥(aux_sym_4713 U ⊓ D.pp y) / 2
def AuxNs458 (U : aux_sym_5898 D.n) (y : aux_sym_3583 D.n ℝ) : Prop := D.aux_sym_5787 U y ∧ ∀ U', D.Sub U' → aux_sym_4713 U ⊓ D.pp y ≤ aux_sym_4713 U' → U ≤ U'
def aux_decl_364 (y : aux_sym_3583 D.n ℝ) : aux_sym_5898 D.n := sInf {U | D.Sub U ∧ y ∈ aux_sym_4713 U}
def sd (y : aux_sym_3583 D.n ℝ) : ℕ := D.aux_sym_5355 (D.aux_decl_364 y) y
def AuxNs313 (U : aux_sym_5898 D.n) (N : ℕ) : Prop := 0 < N ∧ ∀ a, ∃ b, aux_sym_7755 b ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 b) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0
def aux_sym_5807 (M : ℕ) : Subgroup (aux_sym_5527 D.n) := Subgroup.closure {γ | auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1}
def aux_sym_6532 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℝ := -(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2))
def aux_sym_905 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := ad D.L ℂ (aux_sym_135 y)
def pm (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := (2 : ℂ)⁻¹ • (I • D.aux_sym_905 y - D.aux_sym_905 y ^ 2)
def aux_sym_68 (y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := -((2 : ℂ)⁻¹ • (I • D.aux_sym_905 y + D.aux_sym_905 y ^ 2))
def co (y₁ y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℂ :=
  I • ((D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁))⁻¹ *ᵥ (D.pm y *ᵥ aux_sym_135 y₁))
def e2 (Z : aux_sym_3583 D.n ℂ) : aux_sym_5046 D.n ℂ := 1 + ad D.L ℂ Z + (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2
def aux_sym_1065 (Z : aux_sym_3583 D.n ℂ) (x y : aux_sym_3583 D.n ℝ) : Prop :=
  y ∈ D.X ∧ D.aux_sym_68 y *ᵥ (aux_sym_135 y - D.e2 Z *ᵥ aux_sym_135 x) = aux_sym_135 y - D.e2 Z *ᵥ aux_sym_135 x
def aux_sym_8435 (f : aux_sym_3583 D.n ℝ → ℂ) : Prop :=
  ∃ φ : aux_sym_3583 D.n ℂ → ℂ, DifferentiableOn ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)
def AuxNs4853 (y : ℂ → aux_sym_3583 D.n ℝ) : Prop := aux_sym_9078.aux_sym_8435 (fun t => D.co D.y₀ (y t)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.X) ∧
  ∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0
def AuxNs5301 (v : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : Prop := D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.aux_sym_68 y) * v * D.aux_sym_68 y = 0
def aux_sym_4913 : Set (aux_sym_3583 D.n ℝ → ℂ) := {f | D.aux_sym_8435 f ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
def aux_sym_9256 (g : aux_sym_5046 D.n ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ := (D.aux_sym_68 D.y₀ * g * D.e2 (D.co D.y₀ y) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀)).det
def AuxStruct153 (M k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop := f ∈ D.aux_sym_4913 ∧
  ∀ γ ∈ D.aux_sym_5807 M, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ k * f y
def Hom (D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop :=
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ ∀ y ∈ D.X, α.map (Rat.cast : ℚ → ℝ) *ᵥ y ∈ D'.X
def AuxNs199 (D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := α.rank = D.n ∧ D.n = D'.n ∧ D.Hom D' α

structure AuxNs3719 where
  m : ℕ
  N : Fin m → aux_sym_3583 D.n ℤ
  K : Set (aux_sym_3583 D.n ℝ)
  aux_sym_1588 : IsCompact K ∧ K ⊆ D.X
  ind : LinearIndependent ℤ N
  aux_sym_1126 : ∀ i j k, ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0
  pos : ∀ z : Fin m → ℂ, (∀ j, 0 ≤ (z j).im) → ∀ x ∈ D.X, ∃ y, D.aux_sym_1065 (∑ j, z j • fun i => (N j i : ℂ)) x y
  aux_sym_2926 : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → ∀ x ∈ K, ∀ y,
    D.aux_sym_1065 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B
variable {D}
def AuxNs3719.aux_sym_4347 (c : D.AuxNs3719) (z : Fin c.m → ℂ) : aux_sym_3583 D.n ℂ := ∑ j, z j • fun i => (c.N j i : ℂ)
def AuxNs3719.set (c : D.AuxNs3719) : Set (aux_sym_3583 D.n ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ c.K, D.aux_sym_1065 (c.aux_sym_4347 fun j => I * t j) x y}
def AuxNs3719.Ext (c : D.AuxNs3719) (M : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ))
    (Θ : (Fin c.m → ℂ) × aux_sym_3583 D.n ℂ → κ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Θ (Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K)) ∧
    (∀ p ∈ Metric.closedBall (0 : Fin c.m → ℂ) 1 ×ˢ (D.co D.y₀ '' c.K), ∀ T ∈ 𝒯, (∃ j, p.1 j = 0) → ∏ i ∈ T, Θ p i = 0) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ x₀ ∈ c.K, ∀ᶠ x in nhdsWithin x₀ D.X, ∀ z y, (∀ j, -η < (z j).im) → D.aux_sym_1065 (c.aux_sym_4347 z) x y →
      aux_sym_5591 (Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x)) (θ y)
variable (D)
structure Base (M : ℕ) {κ : Type} [Fintype κ] (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) : Prop where
  aux_sym_5811 : ∀ i, (fun y => θ y i) ∈ D.aux_sym_4913
  full : ∃ k, 0 < k ∧ ∀ j f, D.AuxStruct153 M (k * j) f ↔
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
  model : aux_sym_9078.F.AuxNs400 D.X θ 𝒯
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_5591 (θ y) (θ y') ↔ ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y
  aux_sym_8220 : ∀ y, D.AuxNs4853 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  ext : ∀ c : D.AuxNs3719, ∃ Θ, c.Ext M θ 𝒯 Θ
  low : ∃ 𝒞 : Set D.AuxNs3719, 𝒞.Finite ∧ (∀ y ∈ D.X, ∃ γ ∈ D.aux_sym_5807 M, ∃ c ∈ 𝒞, aux_sym_47 γ y ∈ c.set) ∧
    ∀ c ∈ 𝒞, ∃ Θ, c.Ext M θ 𝒯 Θ ∧ ∀ p ∈ Metric.closedBall 0 1 ×ˢ (D.co D.y₀ '' c.K), Θ p ≠ 0
abbrev aux_sym_7954 := (ℂ ≃+* ℂ) → aux_sym_3583 D.n ℝ → aux_sym_3583 D.n ℝ → (ℕ → aux_sym_5046 D.n ℤ) → Prop
structure AuxNs171 where
  r : ℕ → ℕ
  θ : ∀ M, aux_sym_3583 D.n ℝ → Fin (r M) → ℂ
  𝒯 : ∀ M, Finset (Finset (Fin (r M)))
  ζ : ℕ → ℂ
  AuxNs1714 : D.aux_sym_7954
  base : ∀ M, 0 < M → 3 ∣ M → D.Base M (θ M) (𝒯 M) ∧ IsAlgebraic ℚ (ζ M)
  wf : ∀ σ y y' u, AuxNs1714 σ y y' u → y ∈ D.X ∧ y' ∈ D.X ∧ aux_sym_2711 3 (u 3) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → aux_sym_2711 N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → ∀ a,
      aux_sym_2711 N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
        ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)
  ex : ∀ M σ, 0 < M → 3 ∣ M → σ (ζ M) = ζ M → (∀ y ∈ D.X, ∃ y' u, AuxNs1714 σ y y' u ∧ aux_sym_2711 M (u M) 1) ∧
    ∀ y y' u, AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → aux_sym_9078.F.AuxNs39 D.X (θ M) σ y y'
  one : ∀ y ∈ D.X, ∀ y' u, AuxNs1714 (RingEquiv.refl ℂ) y y' u ↔
    ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y ∧ ∀ N, 0 < N → aux_sym_2711 N (u N) γ.1
  inv : ∀ σ y y' u, AuxNs1714 σ y y' u → ∃ u', AuxNs1714 σ.symm y' y u' ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N * u N) 1
  mul : ∀ σ σ' y y' y'' u u', AuxNs1714 σ y y' u → AuxNs1714 σ' y' y'' u' → AuxNs1714 (σ.trans σ') y y'' fun N => u' N * u N
  lin : ∀ M σ y y' u, 0 < M → 3 ∣ M → AuxNs1714 σ y y' u → ∃ A : Matrix (Fin (r M)) (Fin (r M)) ℂ, A.det ≠ 0 ∧
    ∀ x ∈ D.X, (∃ x' v, AuxNs1714 σ x x' v ∧ aux_sym_2711 M (v M) (u M)) ∧
      ∀ x' v, AuxNs1714 σ x x' v → aux_sym_2711 M (v M) (u M) → aux_sym_5591 (fun i => σ (θ M x i)) (A *ᵥ θ M x')
end AuxStruct54

structure aux_sym_10109 where
  C : ∀ D : AuxStruct54, D.AuxNs171

end aux_sym_6671
