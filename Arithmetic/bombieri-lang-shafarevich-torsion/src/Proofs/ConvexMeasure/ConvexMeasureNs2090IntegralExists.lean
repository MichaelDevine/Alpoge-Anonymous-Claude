import Mathlib
import Proofs.ConvexMeasure.ConvexMeasureNs2090ConvexMeasureMem
import Proofs.ConvexMeasure.ConvexMeasureNs2090CardAbsLe

set_option autoImplicit false

namespace CoreArithmeticNs1418.ConvexMeasureNs2090

open MatrixLinearNs610.K MatrixLinearNs610.K.CoreArithmeticNs1292 MatrixLinearNs610.K.MatrixLinearNs2240 MatrixLinearNs610.K.CoreArithmeticNs2598 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_ne_zero_hyp_520 μ ι : Type} [Fintype κ] [Fintype h_ne_zero_hyp_520] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : CoreArithmeticNs812 X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem IsIntegralExistsPred [DecidableEq h_ne_zero_hyp_520] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (h_ne_zero_hyp_520 ⊕ μ → ℝ)) {g : (μ → ℝ) → h_ne_zero_hyp_520 → ℝ}
    (hg : Continuous g) (S : Finset h_ne_zero_hyp_520) {b : ℕ → ℕ} (coreArithmeticDef_2492 : Monotone b) (hC : MatrixLinearNs2216 C M ξ) (hb : IsFinrankLePred52 C b)
    (h : MatrixLinearNs1560 C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → h_ne_zero_hyp_520 → ℝ} (hH : ∀ i, MatrixLinearNs2040 C M fun x => H x i)
    (s : h_ne_zero_hyp_520 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ IsClosedSchemeExistsPred C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      card_abs_le_of_finrank_lem hC.smooth (combinatorics_graph_prop_of_finrank_lem_2 hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := h.artin_galois_mem_lem_526
  have cH := matrix_linear_prop_lem_1638 hC.smooth (convex_measure_eq_lem_2312 hH)
  have c1 := convex_measure_eq_lem_2906 cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((h_ne_zero_hyp_520 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((matrix_linear_eq_lem_2720 X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => core_arithmetic_eq_lem_16082 (deriv_eq_lem_330 matrix_linear_eq_lem_2720 hC (convex_measure_eq_lem_2312 hH) e)
      (core_arithmetic_prop_lem_1040 (log_sum_prod_exists_lem e) (M.le_add_right M))).1 hd'.symm
  have combinatoricsGraphDef_120 : (C.core_arithmetic_eq_lem_236 J).U = MatrixLinearNs2330 C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := deriv_eq_of_diff_lem_8 ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [core_arithmetic_eq_lem_9840, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => finrank_bij_eq_of_inj_lem hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := core_arithmetic_prop_lem_1792 hC mvpolyPolyDef_950
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.matrix_linear_prop_lem_1924
  have h_eq_hyp_7532 := matrix_linear_prop_lem_970 hN.smooth p1
  have hL := combinatoricsGraphDef_120 ▸ finrank_cont_deriv_eq_lem hd hC.smooth.1 c1
  have h_lt_hyp_1960 : ∀ i, MatrixLinearNs2040 (C.core_arithmetic_eq_lem_236 J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (core_arithmetic_prop_lem_552 J (hH i)).mono le
  have cl := h.cd.mono (show (C.core_arithmetic_eq_lem_236 J).U ⊆ C.U from fun _ h => h.1)
  have IsNormLePred22 : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    IsClosedSchemeExistsPred ((C.core_arithmetic_eq_lem_236 J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => ⟨v, Z, matrix_linear_mem_lem_1776, fun x hx => ⟨⟨⟨(matrix_linear_ne_zero_lem_38 x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (matrix_linear_ne_zero_lem_38 x hx).1.1.2⟩, (matrix_linear_ne_zero_lem_38 x hx).1.2⟩, (matrix_linear_ne_zero_lem_38 x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, matrix_linear_mem_lem_1776, fun x hx => ⟨⟨⟨combinatoricsGraphDef_120.ge (matrix_linear_ne_zero_lem_38 x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (matrix_linear_ne_zero_lem_38 x hx).1.2⟩,
      (matrix_linear_ne_zero_lem_38 x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have h_step_hyp_17594 : IsOpen (G k) := hB.inter ((convex_measure_eq_of_finrank_lem hd (h_eq_hyp_7532.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage IsNormLePred22)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ IsClosedSchemeExistsPred (C.core_arithmetic_eq_lem_236 J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((h_step_hyp_17594.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((convex_measure_eq_of_finrank_lem hd hL.1 (convex_measure_eq_lem_2906 (matrix_linear_prop_lem_1638 hN.smooth (convex_measure_eq_lem_2312 h_lt_hyp_1960)) cl)).preimage
          ((IsNormLePred22.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using convex_measure_mem_of_compact_abs_lem hL h_eq_hyp_7532 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => coreArithmeticDef_2492 (by omega)) hN (combinatorics_graph_eq_lem_118 hC.smooth mvpolyPolyDef_950 hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (core_arithmetic_prop_lem_552 J (log_sum_prod_exists_lem e φ)).mono le⟩, fun j => (core_arithmetic_prop_lem_552 J (h.matrix_linear_eq_of_mvpoly_poly_lem_274 j)).mono le,
        fun x hx => h.IsMvpolyPolyCardExistsPred10 x hx.1⟩ (h2.trans le) (hM.trans le) h_lt_hyp_1960 (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (coreArithmeticDef_2492 ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end CoreArithmeticNs1418.ConvexMeasureNs2090
