import Proofs.ConvexMeasure.ConvexMeasureNs988ConvexMeasureLe

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1064
variable {n : ℕ}

theorem deriv_eq_lem_6 {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem matrix_linear_eq_lem_12540 {g g' : E n → CoreArithmeticNs1920 n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : IsConvexMeasureEventuallyPred24 g θ y₀) (q : IsConvexMeasureEventuallyPred24 g' θ' y₀) :
    IsConvexMeasureEventuallyPred24 (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold IsConvexMeasureEventuallyPred24 at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => deriv_eq_lem_6 a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q.2 j k
  unfold polynomialRingsDef_2 at p1 witt_subspace_eq_lem_336 ⊢
  unfold core_arithmetic_eq_zero_lem_70 at p2 core_arithmetic_exists_lem_182 ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 ⊢
  exact ⟨by linear_combination p1 + a * witt_subspace_eq_lem_336, by linear_combination p2 + a * core_arithmetic_exists_lem_182⟩

theorem matrix_linear_eq_lem_13862 (y₀ : E n) : IsConvexMeasureEventuallyPred24 (fun _ => (0 : CoreArithmeticNs1920 n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [polynomialRingsDef_2, core_arithmetic_eq_zero_lem_70]⟩

theorem matrix_linear_eq_lem_6278 {Z : MatrixLinearNs2890 n} (g g' : Z.M → CoreArithmeticNs1920 n) (a : ℂ) (c : ComplexAnalyticNs64 n Z.M) :
    convexMeasureDef_610 (fun x => g x + a • g' x) c = fun y => convexMeasureDef_610 g c y + a • convexMeasureDef_610 g' c y := by
  funext y
  simp only [convexMeasureDef_610, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem combinatorics_graph_eventually_lem_28 {Z : MatrixLinearNs2890 n} (c : ComplexAnalyticNs64 n Z.M) : convexMeasureDef_610 (fun _ => (0 : CoreArithmeticNs1920 n)) c = fun _ => 0 := by
  funext y
  simp only [convexMeasureDef_610, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : MatrixLinearNs2890 n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M) (g₀ : Z₀.M → CoreArithmeticNs1920 n) (g : Z.M → CoreArithmeticNs1920 n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (val_fld_6330 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g₀ c₀) val_fld_6330 (c₀ x) ∧ IsConvexMeasureEventuallyPred24 (convexMeasureDef_610 g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ convexMeasureDef_870 η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (mvpoly_poly_tot_deg_le_lem_236 j ∘L mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) y) - ∑ j, val_fld_6330 y j • mvpoly_poly_tot_deg_le_lem_236 j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : ComplexAnalyticNs64 n Z₀.M} {c : ComplexAnalyticNs64 n Z.M}

theorem matrix_linear_eq_lem_5878 {g₀ g₀' : Z₀.M → CoreArithmeticNs1920 n} {g g' : Z.M → CoreArithmeticNs1920 n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨val_fld_6330, θ, ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := p
  obtain ⟨h_step_hyp_22604, θ', ψ', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q
  refine ⟨fun y => val_fld_6330 y + a • h_step_hyp_22604 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_6278]; exact matrix_linear_eq_lem_12540 a p1 witt_subspace_eq_lem_336
  · rw [matrix_linear_eq_lem_6278]; exact matrix_linear_eq_lem_12540 a p2 core_arithmetic_exists_lem_182
  filter_upwards [core_arithmetic_ne_zero_lem_70, matrix_linear_ne_zero_lem_334] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : convexMeasureDef_870 (fun x => η x + a • η' x) c₀ y = convexMeasureDef_870 η c₀ y + a • convexMeasureDef_870 η' c₀ y := rfl
  rw [e, p.2, q.2, deriv_eq_lem_6 a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem core_arithmetic_eq_lem_32 : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [combinatorics_graph_eventually_lem_28]; exact matrix_linear_eq_lem_13862 _
  · rw [combinatorics_graph_eventually_lem_28]; exact matrix_linear_eq_lem_13862 _
  · simp [convexMeasureDef_870]

theorem sum_mem_lem_1488 {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → CoreArithmeticNs1920 n} {g : ι → Z.M → CoreArithmeticNs1920 n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using core_arithmetic_eq_lem_32
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using matrix_linear_eq_lem_5878 1 (h i) ih

theorem matrix_eq_lem_36 {A B : CoreArithmeticNs1920 n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem matrix_linear_eq_lem_1060 {ι : Type} (s : Finset ι) {A : ι → CoreArithmeticNs1920 n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end MatrixLinearNs1064

open MatrixLinearNs1064 in
theorem matrix_linear_eq_lem_12882 : CoreArithmeticNs2628 → IsMatrixLinearEqPred1008 → IsContDetIntegralEqPred → IsContDetExistsPred2 → IsDetSumIntegralEqPred := by
  intro h matrix_linear_eventually_lem_124 core_arithmetic_eq_lem_13686 supp_coeff_eq_lem_16 n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : ComplexAnalyticNs64 n Z₀.M) (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c₀ ∧ IsDiffMemPred c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, val_fld_6330, θ, ψ, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, polynomial_rings_le_lem_1128, sum_mem_lem_1488 _ fun i => hξ i x c₀ c a1 a2 a3 polynomial_rings_le_lem_1128, val_fld_6330, θ, ψ, polynomial_rings_le_lem_1056⟩
  have cont : ∀ {g : E n → CoreArithmeticNs1920 n} {θ y}, IsConvexMeasureEventuallyPred24 g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := supp_coeff_eq_lem_16 n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨val_fld_6330, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := supp_coeff_eq_lem_16 n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, polynomial_rings_le_lem_1128, ⟨val_fld_6330, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, polynomial_rings_le_lem_1128, cont p⟩
  haveI := K.convex_measure_eq_lem_7024.1
  haveI := K₀.convex_measure_eq_lem_7024.1
  have l₀ := ConvexMeasureNs988.convexMeasureDef_2 K₀.μ d₀
  have l := ConvexMeasureNs988.convexMeasureDef_2 K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : IsMatrixLinearExistsPred646 Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => matrix_eq_lem_36 (matrix_linear_eq_lem_1060 _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨val_fld_6330, θ, ψ, p, -⟩ := matrix_linear_eq_lem_5878 (ε : ℂ) p q
      exact ⟨c₀, val_fld_6330, a1, a3, p⟩⟩
  have k : IsMatrixLinearExistsPred646 Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => matrix_eq_lem_36 (matrix_linear_eq_lem_1060 _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, polynomial_rings_le_lem_1128, p, q⟩ := key x
      obtain ⟨val_fld_6330, θ, ψ, -, p, -⟩ := matrix_linear_eq_lem_5878 (ε : ℂ) p q
      exact ⟨c, θ, a2, polynomial_rings_le_lem_1128, p⟩⟩
  obtain ⟨h_step_hyp_10282⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G (Z₀.linear_recurrence_eq_of_computable_lem _ k₀)).1
  obtain ⟨K'⟩ := (h.IsMvpolyPolyIdealExistsPred44 n V G (Z.linear_recurrence_eq_of_computable_lem _ k)).1
  have v := matrix_linear_eventually_lem_124 n V G (Z.linear_recurrence_eq_of_computable_lem _ k) K' (Z₀.linear_recurrence_eq_of_computable_lem _ k₀) h_step_hyp_10282 Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, polynomial_rings_le_lem_1128, p, q⟩ := key x
    obtain ⟨val_fld_6330, θ, ψ, p⟩ := matrix_linear_eq_lem_5878 (ε : ℂ) p q
    exact ⟨c₀, c, val_fld_6330, θ, ψ, a1, a2, a3, polynomial_rings_le_lem_1128, p⟩⟩
  have r₀ := (core_arithmetic_eq_lem_13686 n V G Z₀ K₀ _ k₀ h_step_hyp_10282).1 (fun _ => 1) continuous_const
  have r₁ := (core_arithmetic_eq_lem_13686 n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end ProjectiveVarieties.CoreArithmeticNs3214
