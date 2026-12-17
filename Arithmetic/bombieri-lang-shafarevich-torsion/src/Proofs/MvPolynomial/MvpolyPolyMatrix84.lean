import Proofs.MvPolynomial.MvpolyPolyMatrix54
import Proofs.Matrix.MatrixDetSubmodule10
import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.Topology.SubgroupComplexTendstoDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxStruct23
open Matrix Complex MvPolynomial
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_decl_156 aux_sym_5701)

section
variable (D : AuxStruct54)
def aux_sym_4778 (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) (f : aux_sym_3583 D.n ℝ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y
def aux_sym_3597 (Γ : Subgroup (aux_sym_5527 D.n)) : Set (aux_sym_3583 D.n ℝ → ℂ) := {f | ∃ k, D.aux_sym_8435 f ∧ aux_sym_4778 D Γ k f ∧ aux_sym_5701 D k f}
def aux_sym_929 (M : ℕ) (Λ : Subgroup (aux_sym_5527 D.n)) : Prop := Λ ≤ D.aux_sym_5807 M ∧ (Λ.subgroupOf (D.aux_sym_5807 M)).FiniteIndex
def aux_sym_7418 (M : ℕ) {κ : Type} (θ : aux_sym_3583 D.n ℝ → κ → ℂ) (k : ℕ) : Prop := 0 < k ∧ ∀ j f, D.AuxStruct153 M (k * j) f ↔
  ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P
def aux_sym_304 (B₀ : aux_sym_2504 D.L D.y₀) (y : aux_sym_3583 D.n ℝ) : Matrix (Fin D.n) (Fin (aux_sym_3558 D.L D.y₀)) ℂ := D.e2 (D.co D.y₀ y) * of B₀
end
def aux_decl_458 {A κ : Type} (b : κ → ℕ) (u : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ y ∈ S, ∀ i, x i = s ^ b i * u y i}
def aux_sym_9784 {κ : Type} (S : Set (κ → ℂ)) (n : ℕ) : Prop := ∀ q : Fin (n + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ S
def auxDef_9645 (P : ∀ (D : AuxStruct54) (_ : ℕ) (κ : Type) [Fintype κ], (aux_sym_3583 D.n ℝ → κ → ℂ) → Finset (Finset κ) → Prop) : Prop :=
  ∀ (D : AuxStruct54) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ 𝒯

def auxDef_9268 : Prop := ∀ D : AuxStruct54, ∃ (B₀ : aux_sym_2504 D.L D.y₀) (T : aux_sym_2504 D.L D.y₀ → aux_sym_3583 D.n ℂ) (d : aux_sym_2504 D.L D.y₀ → ℂ) (c : ℝ), 0 < c ∧
  (∀ F, AnalyticAt ℂ d F ∧ (d F ≠ 0 → AnalyticAt ℂ T F)) ∧
  (∃ C : Matrix (Fin (aux_sym_3558 D.L D.y₀)) (Fin D.n) ℂ, ∀ F, d F = (C * of F).det) ∧ ∀ y ∈ D.X, AuxNs564 D.L D.y₀ y (aux_sym_304 D B₀ y) ∧
    AuxNs564 D.L D.y₀ y (D.aux_sym_68 y * of B₀ :) ∧ ‖d (D.aux_sym_68 y * of B₀ :)‖ * aux_decl_156 D y = 1 ∧
    ‖((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ y).det‖ = c * aux_decl_156 D y ∧ (∀ g : aux_sym_5046 D.n ℂ, d (g * aux_sym_304 D B₀ y :) = D.aux_sym_9256 g y) ∧
    ∀ F, AuxNs564 D.L D.y₀ y F → T F = D.co D.y₀ y ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = aux_sym_304 D B₀ y * u ∧ d F = u.det
def auxDef_11988 : Prop := Lie.aux_sym_8163 → Lie.AuxNs2224 → auxDef_9268
def auxDef_11976 : Prop := ∀ D : AuxStruct54, ContinuousOn (D.co D.y₀) D.X ∧ Bornology.IsBounded (D.co D.y₀ '' D.X) ∧ IsClosed D.X ∧
  (∃ O, IsOpen O ∧ D.co D.y₀ '' D.X = O ∩ LinearMap.range (D.pm D.y₀).mulVecLin) ∧
  ∃ ψ : aux_sym_3583 D.n ℂ → aux_sym_3583 D.n ℝ, ContinuousOn ψ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, ψ (D.co D.y₀ y) = y
def auxDef_11145 : Prop := Lie.aux_sym_8163 → Lie.AuxNs2224 → auxDef_9268 → auxDef_11976
def complexContinuousNormDef_2 : Prop := ∀ D : AuxStruct54, (∀ g, D.aux_sym_8435 (D.aux_sym_9256 g)) ∧ (∀ f, D.aux_sym_8435 f → ContinuousOn f D.X ∧
    (∃ φ, AnalyticOnNhd ℂ φ (D.co D.y₀ '' D.X) ∧ ∀ y ∈ D.X, f y = φ (D.co D.y₀ y)) ∧
    ∀ γ, auxDef_4889 D.L D.y₀ γ → D.aux_sym_8435 fun y => f (aux_sym_47 γ y)) ∧
  ∀ (ι : Type) (f : ι → aux_sym_3583 D.n ℝ → ℂ), (∀ i, D.aux_sym_8435 (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R → ‖f i y‖ ≤ u i) → D.aux_sym_8435 fun y => ∑' i, f i y
def auxDef_331 : Prop := auxDef_9268 → auxDef_11976 → complexContinuousNormDef_2
def complexDerivDistDef_18 : Prop := auxDef_9645 fun D _ _ _ θ _ => ∀ U y, D.aux_sym_5787 U y → ∃ (r : ℝ) (Φ : (Fin (D.aux_sym_5355 U y) → ℂ) → aux_sym_3583 D.n ℝ), 0 < r ∧
  Φ 0 = y ∧ (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.aux_sym_179 U y) ∧
  (∀ f, D.aux_sym_8435 f → DifferentiableOn ℂ (fun w => f (Φ w)) (Metric.ball 0 r)) ∧ ∀ s : ℂ, s ≠ 0 →
    Function.Injective (fderiv ℂ (fun w : Fin (D.aux_sym_5355 U y + 1) → ℂ => (s + w 0) • θ (Φ (Fin.tail w))) 0)
def auxDef_8170 : Prop := Lie.aux_sym_8163 → Lie.AuxNs2224 → F.aux_sym_3740 → auxDef_9268 → auxDef_11976 → complexDerivDistDef_18

def AuxNs1720 : Prop := ∀ D : AuxStruct54, (∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, 1 ≤ C * aux_decl_156 D y * (1 + ‖y‖) ^ k) ∧ ∀ Γ ≤ D.aux_sym_5807 1,
  AuxNs383.aux_sym_4958.aux_sym_25 D.X (fun γ : Γ => aux_sym_47 γ.1) (fun γ => D.aux_sym_9256 (aux_sym_364 D γ.1)) (fun y => √(aux_decl_156 D y)) fun y => 1 + ‖y‖
def auxDef_4056 : Prop := F.aux_sym_3085 → aux_sym_10665.auxDef_10560 → auxDef_9268 → AuxNs1720
def aux_sym_5695 (D : AuxStruct54) (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) (h : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ :=
  ∑' γ : Γ, h (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_364 D γ.1) y ^ k
def auxDef_13823 : Prop := ∀ D : AuxStruct54, ∀ Γ ≤ D.aux_sym_5807 1, (∀ h ∈ D.aux_sym_4913, ∀ᶠ k in Filter.atTop, aux_sym_5695 D Γ k h ∈ D.aux_sym_4913 ∧
    aux_sym_4778 D Γ k (aux_sym_5695 D Γ k h) ∧ aux_sym_5701 D k (aux_sym_5695 D Γ k h) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => h (aux_sym_47 γ.1 y) / D.aux_sym_9256 (aux_sym_364 D γ.1) y ^ k) ∧
  ∀ p ∈ D.X, ∃ Q ∈ D.aux_sym_4913, ∃ e : ℕ, 0 < e ∧ ∀ h ∈ D.aux_sym_4913, h * Q ∈ D.aux_sym_4913 ∧
    (h p ≠ 0 → ∀ᶠ m in Filter.atTop, aux_sym_5695 D Γ (e * m) (h * Q) p ≠ 0)
def auxDef_13693 : Prop := F.aux_sym_3085 → auxDef_11976 → complexContinuousNormDef_2 → AuxNs1720 → auxDef_13823
def auxDef_11677 : Prop := ∀ D : AuxStruct54, ∀ Γ ≤ D.aux_sym_5807 1, aux_sym_3597 D Γ ⊆ D.aux_sym_4913 ∧
  (∀ W, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) W ↔ aux_sym_9078.F.aux_sym_223 D.X D.aux_sym_4913 W ∧ aux_sym_1032 Γ W = W) ∧
  ∀ y ∈ D.X, ∀ T ⊆ D.X, T.Finite → y ∉ aux_sym_1032 Γ T → ∃ f ∈ aux_sym_3597 D Γ, f y ≠ 0 ∧ ∀ t ∈ T, f t = 0
def auxDef_3304 : Prop := F.aux_sym_3085 → auxDef_11976 → complexContinuousNormDef_2 → AuxNs1720 → auxDef_11677
def auxDef_3459 : Prop := F.aux_sym_3085 → auxDef_11677 → auxDef_4396
def auxDef_12162 : Prop := ∀ D : AuxStruct54, ∀ Γ ≤ D.aux_sym_5807 1, ∀ W, aux_sym_223 D.L D.y₀ Γ W ↔ aux_sym_9078.F.aux_sym_223 D.X (aux_sym_3597 D Γ) W
def auxDef_5960 : Prop := F.aux_sym_3085 → auxDef_9268 → complexContinuousNormDef_2 → auxDef_12162

def aux_sym_672 : Prop := auxDef_9645 fun D M _ _ θ 𝒯 => ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
  ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ aux_sym_1032 (D.aux_sym_5807 M) K
def auxDef_2392 : Prop := auxDef_11976 → aux_sym_672
def auxDef_13554 : Prop := auxDef_13075 fun D _ _ _ θ => ∀ U y, D.aux_sym_5787 U y → aux_sym_9784 (aux_decl_458 (fun _ => 1) θ (D.aux_sym_179 U y)) (D.aux_sym_5355 U y + 1)
def auxDef_9088 : Prop := aux_sym_9078.F.AuxNs249 → aux_sym_9078.F.AuxNs452 → aux_sym_9078.F.aux_sym_8323 → F.aux_sym_3740 → auxDef_9491 → auxDef_13554
def AuxNs2474 : Prop := auxDef_13075 fun D M κ _ θ => ∀ k b Λ, ∀ u ∈ D.aux_sym_4913, aux_sym_7418 D M θ k → aux_sym_929 D M Λ → aux_sym_4778 D Λ (k * b) u →
  ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ s : ℂ, ∀ y ∈ D.X, (P.map (eval (s • θ y))).eval (s ^ b * u y) = 0
def auxDef_2488 : Prop := F.aux_sym_3085 → complexContinuousNormDef_2 → AuxNs1720 → AuxNs2474
def mvpolyPolyComplexDef_25 : Prop := ∀ (κ : Type) [Fintype κ] (S : Set (κ ⊕ Unit → ℂ)) (n : ℕ) (P : Polynomial (MvPolynomial κ ℂ)),
  (vanishingIdeal ℂ S).IsPrime → P.Monic → (∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr ())) = 0) →
    aux_sym_9784 ((· ∘ Sum.inl) '' S) n → aux_sym_9784 S n
def auxDef_13616 : Prop := ∀ D : AuxStruct54, (∀ M, 0 < M → aux_sym_929 D 1 (D.aux_sym_5807 M)) ∧ ∀ Γ, AuxNs326 D.L D.y₀ Γ → Γ ≤ D.aux_sym_5807 1 ∧
  ∃ Λ ≤ Γ, aux_sym_929 D 1 Λ ∧ aux_sym_929 D 3 Λ ∧ ∀ γ ∈ D.aux_sym_5807 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def auxDef_6569 : Prop := F.aux_sym_3085 → auxDef_13616
def auxDef_7877 : Prop := auxDef_9645 fun D M _ _ θ 𝒯 => ∀ k b Λ U y, ∀ u ∈ D.aux_sym_4913, aux_sym_7418 D M θ k → aux_sym_929 D M Λ → aux_sym_4778 D Λ (k * b) u → D.aux_sym_5787 U y →
  let A := aux_decl_458 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) (D.aux_sym_179 U y)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), x ∘ Sum.inl ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def auxDef_2835 : Prop := aux_sym_9078.mvpolyIdealComplexDef_48 → F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_10759 → F.compactDef_3 → auxDef_13616 → auxDef_11976 → complexContinuousNormDef_2 → AuxNs1720 → complexDerivDistDef_18 → aux_sym_672 → auxDef_13554 → AuxNs2474 → mvpolyPolyComplexDef_25 → auxDef_7877
def auxDef_12418 : Prop := auxDef_13075 fun D M _ _ _ => ∀ Λ U y, aux_sym_929 D M Λ → D.aux_sym_5787 U y →
  aux_sym_9078.F.auxDef_14139 D.X (aux_sym_3597 D Λ) (aux_sym_1032 Λ (D.aux_sym_179 U y))
def auxDef_1638 : Prop := F.aux_sym_3085 → F.aux_sym_3740 → AuxNs1720 → auxDef_11677 → auxDef_7877 → auxDef_12418
def auxDef_12220 : Prop := ∀ (n : ℕ) (L : MatrixSumStruct n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ aux_sym_8060 L →
  AuxNs326 L J₀ Γ → auxDef_3 L J₀ Γ
def auxDef_537 : Prop := aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.AuxNs197 → aux_sym_9078.F.subgroupComplexDef_8 → aux_sym_9078.F.aux_sym_8323 → aux_sym_9078.F.aux_sym_3199 → F.aux_sym_3085 → F.aux_sym_3740 → F.aux_sym_11004 → auxDef_9491 → auxDef_4396 → auxDef_13616 → complexContinuousNormDef_2 →
  auxDef_11677 → auxDef_12162 → auxDef_12418 → (auxDef_369 → auxDef_12220) ∧ aux_sym_220

end aux_sym_6671.AuxStruct23
