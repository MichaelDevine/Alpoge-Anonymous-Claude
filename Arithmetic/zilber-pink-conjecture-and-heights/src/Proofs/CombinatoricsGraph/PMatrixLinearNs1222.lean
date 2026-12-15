import Mathlib
import Proofs.ArtinGalois.PolynomialRingsNs360ComplexAnalytic42
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev MatrixLinearNs1222 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def CoreArithmeticNs16 : Subring MatrixLinearNs1222 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : MatrixLinearNs1222) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def CoreArithmeticNs16.const (c : ℂ) : CoreArithmeticNs16 := ⟨((fun _ => c : ℂ → ℂ) : MatrixLinearNs1222), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : CoreArithmeticNs16 →+* ℂ := Germ.valueRingHom.comp CoreArithmeticNs16.subtype

def tendstoDef_4 : CoreArithmeticNs16 := ⟨((fun t => t : ℂ → ℂ) : MatrixLinearNs1222), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_eq_lem_208 (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def combinatoricsGraphDef_324 (e : ℕ+) : MatrixLinearNs1222 →+* MatrixLinearNs1222 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_eq_lem_208 e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def matrix_linear_ne_zero_lem_412 (e : ℕ+) : CoreArithmeticNs16 →+* CoreArithmeticNs16 :=
  ((combinatoricsGraphDef_324 e).comp CoreArithmeticNs16.subtype).codRestrict CoreArithmeticNs16 (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_eq_lem_208 e)).symm)

def polynomial_rings_eq_lem_74 (f : CoreArithmeticNs16) : ℂ → ℂ := Quotient.out (f : MatrixLinearNs1222)

theorem combinatorics_graph_exists_lem_274 (f : CoreArithmeticNs16) : ((polynomial_rings_eq_lem_74 f : ℂ → ℂ) : MatrixLinearNs1222) = f := Quotient.out_eq _

theorem combinatorics_graph_eq_lem_4398 (f : CoreArithmeticNs16) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ polynomial_rings_eq_lem_74 f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [combinatorics_graph_exists_lem_274, hgf]

def matrix_linear_eventually_of_cont_lem (F : Polynomial CoreArithmeticNs16) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (polynomial_rings_eq_lem_74 (F.coeff j) s) * Polynomial.X ^ j

theorem artin_galois_eventually_lem_20 (c : ℂ) : ev (CoreArithmeticNs16.const c) = c := rfl

theorem combinatorics_graph_eq_zero_lem_580 : ev tendstoDef_4 = 0 := rfl

theorem combinatorics_graph_eq_lem_956 (e : ℕ+) (f : CoreArithmeticNs16) : ev (matrix_linear_ne_zero_lem_412 e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem combinatorics_graph_eq_lem_2934 (e : ℕ+) : matrix_linear_ne_zero_lem_412 e tendstoDef_4 = tendstoDef_4 ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : MatrixLinearNs1222) =
    ((fun t : ℂ => t : ℂ → ℂ) : MatrixLinearNs1222) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem core_arithmetic_eq_lem_248 {n : ℕ} (z : Fin n → ℂ) : arithmeticAction (fun _ => 1) z = z := by
  funext k
  simp [arithmeticAction, artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem combinatorics_graph_ne_zero_lem_342 : tendstoDef_4 ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : MatrixLinearNs1222) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : MatrixLinearNs1222) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def convexMeasureDef_844 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def ConvexMeasureNs1344 : Prop :=
  (DifferentiableOn ℂ artinGaloisDef_834 MatrixLinearNs4 ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) MatrixLinearNs4) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), discrDef_12 (γ • τ) = discrDef_12 τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ sumDef_200 : ℝ, 0 < sumDef_200 → ∃ C : ℝ, ∀ τ : ℍ, sumDef_200 ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ convexMeasureDef_844 0 ∧ convexMeasureDef_844 0 = 0 ∧
    ∃ IsPolynomialRingsExistsPred146 C : ℝ, ∀ z : ℂ, IsPolynomialRingsExistsPred146 ≤ z.im →
      artinGaloisDef_834 z * convexMeasureDef_844 (complexAnalyticDef_42 z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖artinGaloisDef_834 z‖

def CoreArithmeticNs820 : Prop := Function.Surjective discrDef_12

def combinatoricsGraphDef_230 (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def IsCombinatoricsGraphEqPred22 : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def IsCombinatoricsGraphExistsPred34 : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → combinatoricsGraphDef_230 L = artinGaloisDef_834 (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l →
      combinatoricsGraphDef_230 L = (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ) ∧
    ∀ L L' : PeriodPair, combinatoricsGraphDef_230 L = combinatoricsGraphDef_230 L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def IsCombinatoricsGraphExistsPred36 : Prop := ∀ τ τ' : ℍ, discrDef_12 τ = discrDef_12 τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def CoreArithmeticNs2978 : Prop := IsCombinatoricsGraphEqPred22 ∧ IsCombinatoricsGraphExistsPred34 ∧ IsCombinatoricsGraphExistsPred36

def CoreArithmeticNs20 : Prop :=
  (∀ (e e' : ℕ+) (f : CoreArithmeticNs16), matrix_linear_ne_zero_lem_412 e (matrix_linear_ne_zero_lem_412 e' f) = matrix_linear_ne_zero_lem_412 (e * e') f) ∧
    (∀ f : CoreArithmeticNs16, f ≠ 0 → ∃ (k : ℕ) (u : CoreArithmeticNs16), IsUnit u ∧ f = tendstoDef_4 ^ k * u) ∧
    (∀ u : CoreArithmeticNs16, IsUnit u → ∃ g : CoreArithmeticNs16, (u : MatrixLinearNs1222) = Germ.map Complex.exp (g : MatrixLinearNs1222)) ∧
    IsDomain CoreArithmeticNs16

def PolynomialRingsNs244 : Prop :=
  ∀ (F : Polynomial CoreArithmeticNs16) (sumDef_200 : ℂ), (F.map ev).rootMultiplicity sumDef_200 = 1 →
    ∃ y : CoreArithmeticNs16, ev y = sumDef_200 ∧ F.IsRoot y

def IsPolyExistsPred30 : Prop :=
  ∀ (F : Polynomial CoreArithmeticNs16) (sumDef_200 : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot sumDef_200 →
    ∃ (e : ℕ+) (y : CoreArithmeticNs16), ev y = sumDef_200 ∧ (F.map (matrix_linear_ne_zero_lem_412 e)).IsRoot y

def IsPolyExistsPred12 : Prop :=
  ∀ F : Polynomial CoreArithmeticNs16, F.Monic →
    ∃ (e : ℕ+) (m : Multiset CoreArithmeticNs16),
      F.map (matrix_linear_ne_zero_lem_412 e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def IsPolyEventuallyPred2 : Prop :=
  ∀ F : Polynomial CoreArithmeticNs16, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset CoreArithmeticNs16), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (matrix_linear_eventually_of_cont_lem F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = polynomial_rings_eq_lem_74 y s / polynomial_rings_eq_lem_74 F.leadingCoeff (s ^ (e : ℕ))

def BinaryPolynomial : Prop := IsPolyExistsPred30 ∧ IsPolyExistsPred12 ∧ IsPolyEventuallyPred2

def IsCombinatoricsGraphExistsPred30 : Prop :=
  ∀ h y : CoreArithmeticNs16, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : CoreArithmeticNs16), ev ψ = 0 ∧ (fun s => polynomial_rings_eq_lem_74 h (polynomial_rings_eq_lem_74 ψ s)) =ᶠ[𝓝 0] polynomial_rings_eq_lem_74 (matrix_linear_ne_zero_lem_412 m y)

def IsCombinatoricsGraphExistsPred12 : Prop :=
  ∀ a b : CoreArithmeticNs16, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : CoreArithmeticNs16),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ IsPolynomialRingsExistsPred146 : ℝ, ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im →
      polynomial_rings_eq_lem_74 a (complexAnalyticDef_42 u ^ ((e * m : ℕ+) : ℕ)) / polynomial_rings_eq_lem_74 b (complexAnalyticDef_42 u ^ ((e * m : ℕ+) : ℕ)) =
        artinGaloisDef_834 ((e' : ℂ) * u + polynomial_rings_eq_lem_74 φ (complexAnalyticDef_42 u))

def MatrixLinearNs1854 : Prop := IsCombinatoricsGraphExistsPred30 ∧ IsCombinatoricsGraphExistsPred12

def WittSubspaceStruct134 : Prop :=
  ∀ (n : ℕ) (V : CoreArithmeticNs2430 n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ MatrixLinearNs4,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (ArtinGaloisNs1844 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ MatrixLinearNs4) → artinGaloisDef_534 z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = arithmeticAction γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ MatrixLinearNs4, β.β u i = w

def WittSubspaceStruct214 : Prop :=
  ∀ (n : ℕ) (V : CoreArithmeticNs2430 n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (ArtinGaloisNs1844 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ MatrixLinearNs4) → artinGaloisDef_534 z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = arithmeticAction γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ MatrixLinearNs4, β.β u i = w

def CoreArithmeticNs1156 : Prop := WittSubspaceStruct134 ∧ WittSubspaceStruct214

def PolynomialRingsNs612 : Prop :=
  ∀ (n : ℕ) (V : CoreArithmeticNs2430 n), V.S.Nonempty →
    ∃ 𝓑 : Set (ArtinGaloisNs1844 n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ matrix_linear_eq_zero_lem_172 : Set (Fin n → ℂ), matrix_linear_eq_zero_lem_172.Finite ∧ V.V ⊆ matrix_linear_eq_zero_lem_172 ∪ ⋃ β ∈ 𝓑, artinGaloisDef_534 '' (β.β '' R)

def IsCombinatoricsGraphEqPred8 : Prop := CoreArithmeticNs20 ∧ PolynomialRingsNs244 ∧ BinaryPolynomial ∧ MatrixLinearNs1854 ∧ CoreArithmeticNs1156 ∧ PolynomialRingsNs612

def IsCombinatoricsGraphEqPred14 : Prop := ConvexMeasureNs1344 → CoreArithmeticNs820 → CoreArithmeticNs2978 → IsCombinatoricsGraphEqPred8

end

end PolynomialRingsNs360.P
