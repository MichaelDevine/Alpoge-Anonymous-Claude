import Proofs.WittSubspace.ConvexMeasureGenNsMatrixLinear462
import Proofs.ArtinGalois.ArtinGaloisNs3042MatrixLinearNs730

set_option autoImplicit false
noncomputable section
namespace WittSubspaceNs368.ConvexMeasureGenNs
open Filter Topology Metric MvPolynomial ArtinGaloisNs3042 IntermediateField

variable (S : WittSubspaceNs1120 ℂ)
def cone_2 : Set (S.ι → ℂ) := {x | S.ArtinGaloisNs2186 x ∧ x ≠ 0}
def PolynomialRingsNs712 (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (cone_2 S) ∧ ∃ C : ℝ, ∀ x ∈ cone_2 S, S.matrix_linear_exists_lem_20 x ∈ cone_2 S ∧ G (S.matrix_linear_exists_lem_20 x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def SchemesCurvesNs856 (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[cone_2 S] χ z
def IsMatrixLinearExistsPred16 : Prop := ∀ S : WittSubspaceNs1120 ℂ, (∃ G, PolynomialRingsNs712 S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ cone_2 S | eval x Δ ≠ 0} ∧ ∀ x ∈ cone_2 S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ SchemesCurvesNs856 S χ (x ∘ Sum.inl)
structure SchemesCurvesNs922 (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  sum_exists_of_lin_indep_lem : 0 < π ∧ CoreArithmeticCalculusNs w A
  artin_galois_prop_lem_1672 : Differentiable ℂ ψ ∧ SchemesCurvesNs856 S ψ 0 ∧ ∀ z, ψ z ∈ cone_2 S ∧ S.matrix_linear_exists_lem_20^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.matrix_linear_exists_lem_20^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ SchemesCurvesNs856 S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def IsTensorLiouvilleExistsPred64 : Prop := ∀ S : WittSubspaceNs1120 ℂ, ∀ h ∉ S.I, Nonempty (SchemesCurvesNs922 S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : SchemesCurvesNs922 S h) (G : (S.ι → ℂ) → ℝ)
def matrixDef_200 : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.MatrixLinearNs60 y, ∃ b i, a = σ (y b i)}
structure MatrixLinearNs2500 where
  ι : matrixDef_200 y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  val_fld_2856 : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  prodDef_104 : mvpoly_poly_eq_lem_4 (S.CoreArithmeticNs1748 y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.CoreArithmeticNs1748 y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  polynomial_rings_iff_lem_290 : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ cone_2 S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → SchemesCurvesNs856 S l.ψ z)) ∧ W ∩ cone_2 S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.artin_galois_prop_lem_1672.2.2 z).1⟩ : cone_2 S)) (Subtype.val ⁻¹' W)
def CoreArithmeticNs186 (P : ∀ (S : WittSubspaceNs1120 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : WittSubspaceNs1120 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.WittSubspaceNs1056 Ω → S.IsIdealEqPred10 y → P S Ω y
def CoreArithmeticNs2176 : Prop := CoreArithmeticNs186 fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : SchemesCurvesNs922 S (h * g), ∃ l' : SchemesCurvesNs922 S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (MatrixLinearNs2500 y l')
variable {y l} (e : MatrixLinearNs2500 y l)
def PolynomialRingsNs2078 (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def CoreArithmeticNs170 : Set (Equiv.Perm (E S.n)) := {k | PolynomialRingsNs2078 G e Set.univ k ∧ PolynomialRingsNs2078 G e Set.univ k.symm}
def CoreArithmeticNs20 : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ CoreArithmeticNs170 G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def IsPolynomialRingsEqPred1054 (P : ∀ {S : WittSubspaceNs1120 ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : SchemesCurvesNs922 S h},
    ((S.ι → ℂ) → ℝ) → MatrixLinearNs2500 y l → Prop) : Prop :=
  CoreArithmeticNs186 fun S _ _ _ y => ∀ h (l : SchemesCurvesNs922 S h) G (e : MatrixLinearNs2500 y l), PolynomialRingsNs712 S G → P G e
def IsMvpolyPolyAbsExistsPred12 : Prop := IsPolynomialRingsEqPred1054 fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, PolynomialRingsNs2078 G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ CoreArithmeticNs170 G e, k 0 = 0 → ConvexMeasureNs1494 l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ CoreArithmeticNs170 G e, ∃ k₀ ∈ CoreArithmeticNs170 G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ ConvexMeasureNs1494 l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def IsMatrixLinearExistsPred80 : Prop := IsPolynomialRingsEqPred1054 fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, PolynomialRingsNs2078 G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ CoreArithmeticNs20 G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def IsAbsExistsPred366 : Prop := IsPolynomialRingsEqPred1054 fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.MatrixLinearNs60 y, ∃ τ ∈ T, τ ∈ S.MatrixLinearNs60 y ∧ ∃ k ∈ CoreArithmeticNs20 G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def InjStruct50 : Prop := CoreArithmeticNs186 fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.CoreArithmeticNs1748 y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.MatrixLinearNs60 y
def IsMatrixLinearEqPred2018 : Prop := IsMatrixLinearExistsPred16 → IsTensorLiouvilleExistsPred64 → CoreArithmeticNs2176 → IsMvpolyPolyAbsExistsPred12 → IsMatrixLinearExistsPred80 → IsAbsExistsPred366 → InjStruct50
def IsFinrankPrimeValExistsPred : Prop := CoreArithmeticNs186 fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.CoreArithmeticNs1748 y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.MatrixLinearNs60 y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ linear_recurrence_le_lem (y 0) ⊆ F' ∧
  0 < (adjoin (S.CoreArithmeticNs1748 y) (linear_recurrence_le_lem (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.CoreArithmeticNs1748 y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (mvpoly_poly_eq_lem_4 (S.CoreArithmeticNs1748 y) (linear_recurrence_le_lem (y 0)) ≠ 0 → ∃ a ∈ linear_recurrence_le_lem (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def IsArtinGaloisEqPred2000 : Prop := IsMatrixLinearExistsPred16 → IsTensorLiouvilleExistsPred64 → CoreArithmeticNs2176 → IsMvpolyPolyAbsExistsPred12 → IsSubmoduleMatrixTendstoIffPred → InjStruct50 → IsFinrankPrimeValExistsPred

end WittSubspaceNs368.ConvexMeasureGenNs
