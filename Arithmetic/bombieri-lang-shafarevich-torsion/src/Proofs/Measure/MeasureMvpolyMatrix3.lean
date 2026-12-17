import Proofs.General.AuxDefs4
import Proofs.Measure.MeasureDerivationMvpolyIff
import Proofs.Matrix.MatrixDetSubmoduleLt
import Proofs.Measure.MeasurableMeasureIntegralEq10
import Proofs.MvPolynomial.MvpolyMatrixDet36
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology aux_sym_4033 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace aux_sym_7646
open AuxNs3609 MeasurableMeasureNs53

theorem AuxNs557 : AuxStruct3 → auxDef_8798 → mvpolyComplexDerivDef_4 → auxDef_10510 → auxDef_107 → integralMvpolyComplexDef_2 → aux_sym_388 := by
  intro _ aux_sym_3644 sl co h_step_23346 aux_sym_10448 k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, aux_sym_10729, hs⟩ := aux_sym_3644 k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := aux_sym_10448 p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ h_step_1397 hA aux_sym_1508 S ⟨B', c', hsup⟩ ⟨M, hM⟩ aux_sym_3262
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, aux_sym_3783⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have aux_sym_6736 : 1 ≤ R := aux_sym_3783 ▸ le_add_of_nonneg_right (norm_nonneg _)
  have aux_sym_6256 : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => aux_sym_3783 ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R aux_sym_6736 aux_sym_6256
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h h_step_1397 hA
  obtain ⟨aux_sym_6612, r1, r2⟩ := aux_sym_6549 (B₀ := B₀) c₁ c aux_sym_10729 aux_sym_6736
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have h_step_30130 : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, aux_sym_10544⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have aux_sym_599 : IsOpen V := aux_sym_10544 ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [aux_sym_10544] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, h_step_30130 w ▸ a.2⟩
  have m₀ : w₀ ∈ V := aux_sym_10544 ▸ ⟨Metric.mem_ball_self aux_sym_6612, (h_step_30130 w₀).symm ▸ d0⟩
  have sV : auxDef_2664 (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨aux_sym_599, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have h_step_34247 : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => aux_sym_3783 ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨aux_sym_3836, e'⟩ := aux_sym_8886 (p := p) co S aux_sym_599 sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), aux_sym_333 ϑ (fun w => aux_sym_10091 (Φ w : A →+* ℂ) G')
      (fun w => P.aux_sym_10091 (Φ w : A →+* ℂ)) w v = complex_aux_5 ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => aux_sym_1508 V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖complex_aux_5 ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (aux_sym_10091 (Φ w₀ : A →+* ℂ) G') (P.aux_sym_10091 (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ aux_sym_6612 r2 ((h_step_30130 w₀).symm ▸ d0) fun w a b => by
      have aux_sym_4542 : w ∈ V := aux_sym_10544 ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (AuxNs3609.aux_sym_82 co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, aux_sym_1771, -, aux_sym_5811⟩ := S.iter.aux_sym_5811 p _ _ _ _ aux_sym_3836 w aux_sym_4542
        obtain ⟨η, h_step_4962, eη⟩ := aux_sym_5811 0 ![]
        refine ((aux_decl_458 aux_sym_1771 h_step_4962.continuousAt).pow 2).congr ?_
        filter_upwards [eη, aux_sym_599.mem_nhds aux_sym_4542] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w aux_sym_4542, aux_decl_322 (f := fun w => ν (aux_sym_10091 (Φ w : A →+* ℂ) G') (P.aux_sym_10091 (Φ w : A →+* ℂ))) (aux_sym_10544 ▸ h_step_23346 p w₀ _ _)
          (S.iter.const p _ _ _ _ aux_sym_3836) m₀ aux_sym_4542]
        refine S.iter.sup p _ _ _ _ aux_sym_3836 w aux_sym_4542 _ fun x aux_sym_4537 β h0 t ht => ?_
        have o := (aux_sym_7477 G' _ x).2 aux_sym_4537
        have h_step_51736 : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [aux_eq_lem_6248] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w aux_sym_4542).2 x o β h_step_51736 t fun i =>
          ⟨fun a => (aux_lem_22044 (((S.patch.aux_sym_8060 ℂ _ x o).2 β h_step_51736).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [AuxNs4935.aux_sym_10091, eval_map] using q
      · have aux_sym_7858 : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (aux_sym_599.mem_nhds (by simpa using aux_sym_4542))
        refine MeasurableMeasureNs53.aux_decl_213 (S.iter.first p _ _ _ _ aux_sym_3836 w aux_sym_4542 (e w aux_sym_4542 _ _ ▸ AuxNs3609.aux_sym_82 co S δ (Φ w)) z)
          (aux_sym_7858.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w aux_sym_4542, e w aux_sym_4542, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_3262 (Φ w) (2 * R) z (by linarith) (lo w aux_sym_4542).2) 2
  rw [← aux_sym_10544, h_step_34247] at h1
  refine aux_sym_373 (sq_nonneg _) (by positivity) aux_sym_6736 h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ aux_sym_3836 ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, aux_sym_6438.mono fun _ b => (aux_sym_7477 G' _ _).2 b, aux_sym_6135⟩
    have t := integral_sum_eq_of_measurable_lem D (fun i z => ‖(P.aux_sym_10091 (Φ z.1 : A →+* ℂ)).aux_sym_198 (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((aux_sym_7646.aux_sym_8701.aux_lem_9925 σ J J' p _ _ _ _ aux_sym_3836 z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' aux_sym_599.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [aux_eq_lem_436]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (aux_sym_6256 l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) aux_sym_6736]

end aux_sym_7646
