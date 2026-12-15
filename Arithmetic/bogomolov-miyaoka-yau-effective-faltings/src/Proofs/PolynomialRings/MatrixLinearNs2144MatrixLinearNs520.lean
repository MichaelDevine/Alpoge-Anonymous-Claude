import Proofs.MatrixLinear.MatrixLinearNs2144Deriv88
import Proofs.LinearRecurrence.LinearRecurrenceNs130MvpolyPolyIff
import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRings960

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type} [TopologicalSpace Y]

structure MatrixLinearNs520 (φ : A) (U : MatrixLinearNs626 Y 1) (x : Y → A →ₐ[ℂ] ℂ) : Prop where
  core_arithmetic_prop_lem_162 : U.IsMatrixLinearEqPred1430
  proj : ∀ z ∈ U.Ω, x z φ = U.p z 0
  injOn : InjOn x U.Ω
  cofinite : (x '' U.Ω)ᶜ.Finite
  exists_ne_zero : ∀ y : A, y ≠ 0 → ∃ z ∈ U.Ω, x z y ≠ 0
  matrix_linear_prop_of_norm_lem_16 : ∀ y : A, U.MatrixLinearNs1264 fun z => x z y
  deriv_abs_eq_zero_lem : ∀ h, U.MatrixLinearNs1264 h → (∃ z ∈ U.Ω, h z ≠ 0) → {z ∈ U.Ω | h z = 0}.Finite

private theorem polynomial_rings_prop_lem_1954 {n : ℕ} {U : MatrixLinearNs626 Y n}
    (H : ∀ h : Y → ℂ, U.ComplexAnalyticNs154 h → (∀ z, h z = 0 ∨ h z = 1) → (∀ z ∈ U.Ω, h z = 0) ∨ ∀ z ∈ U.Ω, h z = 1) :
    IsPreconnected U.Ω := by
  classical
  intro U₁ U₂ hU₁ hU₂ hsub ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩
  by_contra coeff_ne_zero_of_val_lem
  have artin_galois_prop_lem_1672 : U.ComplexAnalyticNs154 fun z => if z ∈ U₁ then 1 else 0 := by
    intro O σ hσ ξ hξ
    have hcont : ContinuousAt σ ξ := hσ.2.1.continuousAt (hσ.1.mem_nhds hξ)
    have key : ∀ᶠ η in 𝓝 ξ, (σ η ∈ U₁ ↔ σ ξ ∈ U₁) := by
      rcases hsub (hσ.2.2 ξ hξ).1 with h | h
      · filter_upwards [hcont.preimage_mem_nhds (hU₁.mem_nhds h)] with η hη using iff_of_true hη h
      · filter_upwards [hcont.preimage_mem_nhds (hU₂.mem_nhds h), hσ.1.mem_nhds hξ] with η hη hO
        exact iff_of_false (fun h' => coeff_ne_zero_of_val_lem ⟨σ η, (hσ.2.2 η hO).1, h', hη⟩) fun h' => coeff_ne_zero_of_val_lem ⟨σ ξ, (hσ.2.2 ξ hξ).1, h', h⟩
    refine ((differentiableAt_const (if σ ξ ∈ U₁ then (1 : ℂ) else 0)).congr_of_eventuallyEq
      (key.mono fun η hη => ?_)).differentiableWithinAt
    simp only [Function.comp, hη]
  rcases H _ artin_galois_prop_lem_1672 (fun z => by split_ifs <;> simp) with h | h
  · simpa [h₁] using h z₁ hz₁
  · have n : z₂ ∉ U₁ := fun h' => coeff_ne_zero_of_val_lem ⟨z₂, hz₂, h', h₂⟩
    simpa [n] using h z₂ hz₂

private theorem mvpoly_poly_norm_le_lem_18 {U : MatrixLinearNs626 Y 1} {h : Y → ℂ} (hh : U.MatrixLinearNs1264 h) : ∃ a : ℕ, ∀ β : ℂ, ∃ M : ℝ,
    ∀ z ∈ U.Ω, U.p z 0 ∈ ball β 1 → ‖MvPolynomial.eval (U.p z) U.Δ ^ a * h z‖ ≤ M := by
  obtain ⟨a, C, hC, H⟩ := (MatrixLinearNs116.mvpoly_poly_tot_deg_exists_lem_40 hh).exists
  refine ⟨a, fun β => ⟨C * (1 + (‖β‖ + 1) ^ 2) ^ (a * (U.Δ.totalDegree + 1)), fun z hz hβ => ?_⟩⟩
  have hn : ‖U.p z 0‖ ≤ ‖β‖ + 1 := (norm_lt_of_mem_ball hβ).le
  have hq : matrixNormSumDef (U.p z) ≤ (‖β‖ + 1) ^ 2 := by
    rw [matrixNormSumDef, Fin.sum_univ_one]
    gcongr
  have h0 := MatrixLinearNs116.polynomial_rings_le_lem_1180 (U.p z)
  rw [norm_mul, norm_pow]
  refine (H z hz).trans ?_
  gcongr

theorem polynomial_rings_exists_lem_694 (E : IsMvpolyPolyDegLtPred4) {γ : ℕ} (hA : CoreArithmeticEchelonNs A γ) (hc : IsIntegrallyClosed A) :
    ∃ (k : ℕ) (φ : A) (b : Fin k → A) (U : MatrixLinearNs626 (ℂ × ℂ) 1) (x : ℂ × ℂ → A →ₐ[ℂ] ℂ),
      φ.1.order < 0 ∧ LinearRecurrenceNs4 φ b ∧ MatrixLinearNs520 φ U x := by
  obtain ⟨k, hk, hγ⟩ : ∃ k, 0 < k ∧ 2 * γ ≤ k := ⟨2 * γ + 1, by omega, by omega⟩
  obtain ⟨hj, -⟩ := E.val_fld_2382.2 A γ hA
  obtain ⟨φ, hφA, hφ⟩ := hj k hγ
  obtain ⟨f, hfA, hf⟩ := hj (k + 1) (by omega)
  lift φ to A using hφA
  lift f to A using hfA
  obtain ⟨⟨b, hb⟩, ⟨c, hc0, -⟩, hfin, hF⟩ := E.val_fld_3280 A γ k φ f hA hk hφ hf
  let u : Plane k 0 := (c, fun i => i.elim0)
  obtain ⟨Δ, x, mvpoly_poly_submodule_exists_lem_6, -, hx, hinj, absDef_164⟩ := E.wittSubspaceDef_970 A γ k 0 φ f u hA hk hφ hf hc0 hc
  have H := linear_recurrence_prop_lem_104 E.val_fld_3280 hA hk hφ hf (u := u) hc0 hb hx
  have hsep := (hF 0 u hc0).1
  have coeff_ne_zero_of_val_lem : ∀ y : A, y ≠ 0 → ∃ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem univ, x z y ≠ 0 := fun y hy => by
    by_contra! h
    exact hy (hinj y h)
  have hxi : InjOn x (u.polynomial_rings_mem_of_has_deriv_deriv_lem univ) := fun z hz z' hz' e =>
    Prod.ext (by rw [← (hx z hz).1, ← (hx z' hz').1, e]) (by rw [← (hx z hz).2, ← (hx z' hz').2, e])
  refine ⟨k, φ, b, tensorLiouvilleDef_92 u Δ, x, by rw [hφ.core_arithmetic_eq_zero_of_coeff_lem]; omega, hb, ⟨mvpoly_poly_submodule_exists_lem_6, ?_, ?_⟩, fun z hz => (hx z hz).1, hxi, ?_, coeff_ne_zero_of_val_lem,
    fun y => ((absDef_164 _).1 ⟨y, fun _ _ => rfl⟩).1, fun h hh ⟨z₀, hz₀, h₀⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := coeff_ne_zero_of_val_lem 1 one_ne_zero
    exact ⟨z, hz⟩
  · refine polynomial_rings_prop_lem_1954 fun h artin_galois_prop_lem_1672 matrix_linear_le_lem_662 => ?_
    have hle : ∀ z, ‖h z‖ ≤ 1 := fun z => by rcases matrix_linear_le_lem_662 z with e | e <;> simp [e]
    obtain ⟨e, he⟩ := (absDef_164 h).2 ⟨⟨artin_galois_prop_lem_1672, 0, 1, fun z _ => by simpa using hle z⟩,
      fun β => ⟨1, one_pos, 1, fun z _ => hle z⟩⟩
    have hee : e * (e - 1) = 0 := hinj _ fun z hz => by
      rw [map_mul, map_sub, map_one, ← he z hz]
      rcases matrix_linear_le_lem_662 z with e | e <;> simp [e]
    refine (mul_eq_zero.1 hee).imp (fun h0 z hz => ?_) fun h1 z hz => ?_
    · rw [he z hz, h0, map_zero]
    · rw [he z hz, sub_eq_zero.1 h1, map_one]
  · refine ((eventually_cofinite.1 hsep).biUnion fun T _ => hfin T).subset fun w hw => ?_
    exact mem_biUnion (x := w φ) (fun hs => hw ⟨_, H.linear_recurrence_mem_of_separable_lem hs⟩) rfl
  · obtain ⟨a, ha⟩ := mvpoly_poly_norm_le_lem_18 hh
    obtain ⟨y, hy⟩ := (absDef_164 fun z => MvPolynomial.eval ((tensorLiouvilleDef_92 u Δ).p z) Δ ^ a * h z).2
      ⟨MatrixLinearNs116.polynomial_rings_eq_lem_1782 (MatrixLinearNs116.matrix_linear_eq_lem_12052 (MatrixLinearNs116.mvpoly_poly_eq_lem_316 Δ) a) hh, fun β =>
        (ha β).elim fun M hM => ⟨1, one_pos, M, fun z hz => hM z ⟨mem_univ _, hz.2⟩ hz.1⟩⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (pow_ne_zero a (mvpoly_poly_submodule_exists_lem_6.2.1 z₀ hz₀)) h₀ ((hy z₀ hz₀).trans (map_zero _))
    refine Finite.of_finite_image (f := x) ((deriv_abs_eq_zero_lem hb hfin y hy0).subset ?_) (hxi.mono fun z hz => hz.1)
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    exact (hy z hz).symm.trans (by rw [h0, mul_zero])

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
