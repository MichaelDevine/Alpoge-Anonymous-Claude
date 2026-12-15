import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.MatrixLinearNs718MatrixEq2936
import Proofs.CoreArithmetic.MatrixLinearNs718MatrixDet76
import Proofs.ComplexAnalytic.MatrixLinearNs718ComplexAnalyticIff

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem cont_matrix_abs_eq_lem_6 (g r : ℕ) : ContinuousOn (matrixDef_726 r) {Ω : Matrix (Fin g) (Fin g) ℂ | MatrixLinearNs1282 Ω} := by
  let p : Matrix (Fin g) (Fin g) ℂ → PolynomialRingsNs8 g := fun Ω => (0, fun s => Ω (Quot.out s).1 (Quot.out s).2)
  have c : Continuous p := continuous_const.prodMk (continuous_pi fun s => by fun_prop)
  have e : ∀ Ω, MatrixLinearNs1282 Ω → matrix_linear_le_lem_2338 (p Ω) = Ω := fun Ω h => by
    ext i j
    have : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
    simp only [matrix_linear_le_lem_2338, p, of_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]
      exact h.1.apply _ _
  refine ((diff_analytic_abs_eq_lem (g := g) (r := r)).continuousOn.comp c.continuousOn fun Ω h => ?_).congr fun Ω h => ?_
  · show MatrixLinearNs1282 (matrix_linear_le_lem_2338 (p Ω))
    rwa [e Ω h]
  · simp only [Function.comp_apply, combinatoricsGraphDef_36, e Ω h, p, Complex.exp_zero, one_smul]

theorem core_arithmetic_mem_of_abs_lem_2 (d : 8 ∣ r) (z : r ≠ 0) {w : MatrixLinearNs1568 (Fin g) r → ℂ}
    (h : w ∈ closure {y | ∃ (Ω : _) (c : ℂ), ConvexMeasureNs1340 Ω ∧ y = c • matrixDef_726 r Ω}) (k : CoreArithmeticNs1482 (w · ≠ 0)) : w ∈ IsAbsExistsPred236 g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
    have : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases q : w b = 0
      · simp [q]
      · have : ∀ᶠ δ : ℝ in nhds 0, δ ≤ ‖w b‖ / 2 := eventually_le_nhds (half_pos (norm_pos_iff.2 q))
        filter_upwards [nhdsWithin_le_nhds this] with δ a _
        linarith
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ g * (‖w‖ + δ) := ⟨_, rfl⟩
  have A₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨C, mvpoly_poly_coeff_le_lem_92, IsCoreArithmeticEqPred2394, hC⟩ := matrix_linear_exists_lem_198 g d z (div_pos δ₀ A₀)
  have K : IsCompact ((fun q : ℂ × Matrix (Fin g) (Fin g) ℂ => q.1 • matrixDef_726 r q.2) '' Metric.closedBall 0 A ×ˢ C) :=
    ((isCompact_closedBall 0 A).prod mvpoly_poly_coeff_le_lem_92).image_of_continuousOn (continuous_fst.continuousOn.smul
      ((cont_matrix_abs_eq_lem_6 g r).comp continuous_snd.continuousOn fun q a => IsCoreArithmeticEqPred2394 _ a.2))
  have m := closure_minimal (s := Metric.ball w δ ∩ {y | ∃ (Ω : _) (c : ℂ), ConvexMeasureNs1340 Ω ∧ y = c • matrixDef_726 r Ω}) ?_ K.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self δ₀, h⟩)
  · obtain ⟨⟨c, Ω⟩, a, rfl⟩ := m
    refine ⟨Ω, c, IsCoreArithmeticEqPred2394 _ a.2, ?_, rfl⟩
    rintro rfl
    obtain ⟨b, -, n⟩ := k (fun _ => ⟨0, Nat.pos_of_ne_zero z⟩, fun _ => ⟨0, Nat.pos_of_ne_zero z⟩)
    simp at n
  rintro _ ⟨n, Ω, c, a, rfl⟩
  rw [mem_ball_iff_norm] at n
  have u : ‖c‖ * ‖matrixDef_726 r Ω‖ ≤ ‖w‖ + δ := by
    rw [← norm_smul]
    linarith [norm_sub_norm_le (c • matrixDef_726 r Ω) w]
  have v : ‖c‖ ≤ A := by
    have := mul_le_mul_of_nonneg_left (low d₂ z a.1.1) (norm_nonneg c)
    have := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ g)
    nlinarith
  refine ⟨(c, Ω), ⟨mem_closedBall_zero_iff.2 v, hC Ω a fun b => ?_⟩, rfl⟩
  obtain ⟨b', x, y⟩ := k b
  refine ⟨b', x, ?_⟩
  have a₁ := hδ b' y
  have a₂ := norm_le_pi_norm (c • matrixDef_726 r Ω - w) b'
  have a₃ := norm_sub_norm_le (w b') ((c • matrixDef_726 r Ω) b')
  rw [norm_sub_rev] at a₃
  rw [Pi.sub_apply] at a₂
  have a₄ : ‖(c • matrixDef_726 r Ω) b'‖ ≤ A * ‖matrixDef_726 r Ω b'‖ := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  exact (div_le_iff₀' A₀).2 (by linarith)

theorem submodule_mem_lem_6 (d : 8 ∣ r) (z : r ≠ 0) {v} (h : v ∈ closure (IsAbsExistsPred236 g r)) (k : CoreArithmeticNs1482 (v · ≠ 0)) : v ∈ IsAbsExistsPred236 g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  have s : IsAbsExistsPred236 g r ⊆ ⋃ M ∈ {M : End ℂ (MatrixLinearNs1568 (Fin g) r → ℂ) | CoreArithmeticNs2062 M},
      M '' {y | ∃ (Ω : _) (c : ℂ), ConvexMeasureNs1340 Ω ∧ y = c • matrixDef_726 r Ω} := by
    rintro _ ⟨Ω, c, a, -, rfl⟩
    obtain ⟨Ω', c', M, b, m, -, e⟩ := reduce d₂ z a
    exact Set.mem_biUnion m ⟨_, ⟨Ω', c * c', b, rfl⟩, by rw [e, map_smul, mul_smul]⟩
  have t := closure_mono s h
  rw [(ncard_abs_le_lem_48 z).1.closure_biUnion] at t
  obtain ⟨M, m, t⟩ := Set.mem_iUnion₂.1 t
  obtain ⟨M', -, e⟩ := CoreArithmeticNs2062.core_arithmetic_eq_lem_90 z m
  have e' : M (M' v) = v := by
    rw [← End.mul_apply, mul_eq_one_comm.1 e, End.one_apply]
  have q := image_closure_subset_closure_image M'.continuous_of_finiteDimensional ⟨v, t, rfl⟩
  rw [Set.image_image] at q
  simp only [← End.mul_apply, e, End.one_apply, Set.image_id'] at q
  exact e' ▸ CoreArithmeticNs2062.map m _ (core_arithmetic_mem_of_abs_lem_2 d z q (CoreArithmeticNs2062.core_arithmetic_ne_zero_lem_632 m (by rwa [e'])))

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
