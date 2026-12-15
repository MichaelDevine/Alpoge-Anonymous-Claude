import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ComplexAnalytic.ComplexAnalyticNs96IdealIff104
import Proofs.MatrixLinear.ComplexAnalyticNs96InjExistsMatrix
import Proofs.ConvexMeasure.ConvexMeasureNs970AbsSumMem
import Proofs.MatrixLinear.CoreArithmeticNs3214DetEqMatrix
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties
open ComplexAnalyticNs96 ConvexMeasureNs970

theorem MatrixLinearNs174 : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMonoNeZeroPred → IsMvpolyPolyAbsNeZeroPred → IsMvpolyPolyContExistsPred2 → Bounded2 := by
  intro _ polynomial_rings_eq_lem_2330 sl co h_cont_hyp_104 matrix_linear_le_lem_2338 k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, WittSubspaceNs1172, hs⟩ := polynomial_rings_eq_lem_2330 k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := matrix_linear_le_lem_2338 p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ h_ne_zero_hyp_52 hA deriv_sum_eq_of_coeff_lem S ⟨B', c', hsup⟩ ⟨M, hM⟩ abs_exists_lem_148
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, coreArithmeticDef_1016⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have ArtinGaloisNs1956 : 1 ≤ R := coreArithmeticDef_1016 ▸ le_add_of_nonneg_right (norm_nonneg _)
  have TensorLiouvilleNs130 : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => coreArithmeticDef_1016 ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R ArtinGaloisNs1956 TensorLiouvilleNs130
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h h_ne_zero_hyp_52 hA
  obtain ⟨abelianHeightsDef_526, r1, r2⟩ := sum_mem_of_ideal_lem_10 (B₀ := B₀) c₁ c WittSubspaceNs1172 ArtinGaloisNs1956
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have h_eq_hyp_5196 : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, coreArithmeticDef_2818⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have matrix_linear_le_lem_84 : IsOpen V := coreArithmeticDef_2818 ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [coreArithmeticDef_2818] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, h_eq_hyp_5196 w ▸ a.2⟩
  have m₀ : w₀ ∈ V := coreArithmeticDef_2818 ▸ ⟨Metric.mem_ball_self abelianHeightsDef_526, (h_eq_hyp_5196 w₀).symm ▸ d0⟩
  have sV : IsDiffOnDiffMemPred (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨matrix_linear_le_lem_84, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have h_step_hyp_38766 : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => coreArithmeticDef_1016 ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨IsNormLePred22, e'⟩ := deriv_sum_eq_of_analytic_lem (p := p) co S matrix_linear_le_lem_84 sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), mvpoly_poly_tot_deg_ne_zero_lem ϑ (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G')
      (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) w v = polynomial_rings_eq_lem_5570 ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => deriv_sum_eq_of_coeff_lem V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖polynomial_rings_eq_lem_5570 ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (complexAnalyticDef_134 (Φ w₀ : A →+* ℂ) G') (P.complexAnalyticDef_134 (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ abelianHeightsDef_526 r2 ((h_eq_hyp_5196 w₀).symm ▸ d0) fun w a b => by
      have submodule_eq_lem_196 : w ∈ V := coreArithmeticDef_2818 ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (ComplexAnalyticNs96.matrix_linear_ne_zero_of_matrix_lem_2 co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, matrix_linear_le_lem_368, -, artin_galois_prop_lem_1672⟩ := S.iter.artin_galois_prop_lem_1672 p _ _ _ _ IsNormLePred22 w submodule_eq_lem_196
        obtain ⟨η, h_step_hyp_5670, eη⟩ := artin_galois_prop_lem_1672 0 ![]
        refine ((combinatoricsGraphDef_36 matrix_linear_le_lem_368 h_step_hyp_5670.continuousAt).pow 2).congr ?_
        filter_upwards [eη, matrix_linear_le_lem_84.mem_nhds submodule_eq_lem_196] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w submodule_eq_lem_196, artin_galois_eq_lem_88 (f := fun w => ν (complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (P.complexAnalyticDef_134 (Φ w : A →+* ℂ))) (coreArithmeticDef_2818 ▸ h_cont_hyp_104 p w₀ _ _)
          (S.iter.const p _ _ _ _ IsNormLePred22) m₀ submodule_eq_lem_196]
        refine S.iter.sup p _ _ _ _ IsNormLePred22 w submodule_eq_lem_196 _ fun x IsMatrixLinearLePred76 β h0 t ht => ?_
        have o := (ideal_iff_lem_104 G' _ x).2 IsMatrixLinearLePred76
        have h_deriv_hyp_28 : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [polynomial_rings_eq_lem_2794] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w submodule_eq_lem_196).2 x o β h_deriv_hyp_28 t fun i =>
          ⟨fun a => (polynomial_rings_mem_lem_412 (((S.patch.matrix_linear_nonempty_lem_12 ℂ _ x o).2 β h_deriv_hyp_28).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [ConvexMeasureNs1584.complexAnalyticDef_134, eval_map] using q
      · have matrix_linear_eq_lem_9940 : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (matrix_linear_le_lem_84.mem_nhds (by simpa using submodule_eq_lem_196))
        refine ConvexMeasureNs970.abs_eq_lem_14 (S.iter.first p _ _ _ _ IsNormLePred22 w submodule_eq_lem_196 (e w submodule_eq_lem_196 _ _ ▸ ComplexAnalyticNs96.matrix_linear_ne_zero_of_matrix_lem_2 co S δ (Φ w)) z)
          (matrix_linear_eq_lem_9940.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w submodule_eq_lem_196, e w submodule_eq_lem_196, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (abs_exists_lem_148 (Φ w) (2 * R) z (by linarith) (lo w submodule_eq_lem_196).2) 2
  rw [← coreArithmeticDef_2818, h_step_hyp_38766] at h1
  refine abelian_heights_le_lem_14 (sq_nonneg _) (by positivity) ArtinGaloisNs1956 h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ IsNormLePred22 ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, polynomial_rings_le_lem_1128.mono fun _ b => (ideal_iff_lem_104 G' _ _).2 b, polynomial_rings_le_lem_1056⟩
    have t := abs_sum_mem_of_cont_measurable_lem D (fun i z => ‖(P.complexAnalyticDef_134 (Φ z.1 : A →+* ℂ)).sum_eq_lem_32 (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((ProjectiveVarieties.CoreArithmeticNs3214.matrix_linear_eq_lem_4198 σ J J' p _ _ _ _ IsNormLePred22 z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' matrix_linear_le_lem_84.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [polynomial_rings_eq_lem_156]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (TensorLiouvilleNs130 l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) ArtinGaloisNs1956]

end ProjectiveVarieties
