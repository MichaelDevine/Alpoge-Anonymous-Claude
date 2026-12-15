module

public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureOrderNs4OrderSumLe1474
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.CoreArithmetic.CoreArithmeticNs3422CoreArithmeticLe
import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogSumLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}

theorem sum_mem_lem_1092 {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (h' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ')
    (hc : IsConvexMeasureLePred70 y y') (φ : S.A.M.Sub Unit → ℝ) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', ConvexMeasureOrderNs4.sum_mem_lem_1338 h h' hc φ⟩

theorem CoreArithmeticNs42.convex_measure_eq_lem_2462 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := h.1.range
  obtain ⟨ρ', IsCombinatoricsGraphLtPred34, -⟩ := h'.1.range
  refine tensor_liouville_eq_lem_350 (((ConvexMeasureNs1540.tendsto_le_lem_56 h.1).1.add (ConvexMeasureNs1540.tendsto_le_lem_56 h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ConvexMeasureOrderNs4.convex_measure_le_lem_1824 S.d (h.1.fin i) (h'.1.fin i) (convexMeasureDef_462 i) (IsCombinatoricsGraphLtPred34 i) hi, add_div]

private theorem CoreArithmeticNs42.convex_measure_exists_lem_492 (h : S.CoreArithmeticNs42 y x.1) (a : ℕ) : ∃ w, S.CoreArithmeticNs42 w (S.convex_measure_le_lem_8 a x).1 ∧
    (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (2 * a * S.lam i)) ∧ ∀ i, ConvexMeasureOrderNs4.ConvexMeasureClassesNs2 (w i) (y i) := by
  obtain ⟨ρ, convexMeasureDef_462, -⟩ := h.1.range
  obtain ⟨v, core_arithmetic_eq_lem_15176, le, close, -⟩ := CoreArithmeticNs42.convex_measure_le_lem_8 h a
  choose w fin hD sum_ne_zero_of_abs_lem int steps using fun i => ConvexMeasureOrderNs4.convex_measure_exists_lem_492 S.d (h.1.fin i) (convexMeasureDef_462 i) (a * S.lam i)
  have convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (CoreArithmeticNs3422.core_arithmetic_le_of_tendsto_lem_8 core_arithmetic_eq_lem_15176 fin convex_measure_eq_lem_2568 ?_ (CoreArithmeticNs1618.tendsto_eq_of_abs_lem_12 S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, convex_measure_eq_lem_2568, steps⟩
  · simpa only [Nat.cast_mul] using (CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).convex_measure_le_lem_8 (a * S.lam i)).matrix_linear_eq_lem_3254, close i, sum_ne_zero_of_abs_lem i]
  · filter_upwards [(ConvexMeasureNs1540.tendsto_le_lem_56 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), CoreArithmeticNs1618.convex_measure_eventually_lem_100 S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendsto_log_eq_lem_38 {w : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x.1) (hw : S.CoreArithmeticNs42 w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i)) (convex_measure_eq_lem_2568 : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.logAbsSumDef_2 (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.convexMeasureDef_440 x z)) := by
  have ok : (P₀ R).ConvexMeasureSitesNs2 R := witt_subspace_eq_lem_2346.1
  have lim := (S.abs_eq_lem_1398 ok).logAbsSumDef_2 x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, convex_measure_eq_lem_2568 i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.tendsto_log_eventually_lem] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem convex_measure_eq_lem_2620 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x ⊞ S.convex_measure_le_lem_8 a x') (S.convex_measure_le_lem_8 a z) =
      S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x) (S.convex_measure_le_lem_8 a z) + S.convexMeasureDef_440 (S.convex_measure_le_lem_8 a x') (S.convex_measure_le_lem_8 a z) := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, int, steps⟩ := h.convex_measure_exists_lem_492 a
  obtain ⟨v', hv', convex_measure_eq_lem_2568, steps'⟩ := h'.convex_measure_exists_lem_492 a
  obtain ⟨w, hw, h_step_hyp_63174, -⟩ := (S.prime_eq_lem_232 z).convex_measure_exists_lem_492 a
  have det_eq_lem_278 : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have matrix_linear_mem_lem_64 := tendsto_log_eq_lem_38 (x := S.convex_measure_le_lem_8 a x ⊞ S.convex_measure_le_lem_8 a x') (core_arithmetic_eq_lem_15176.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (convex_measure_eq_lem_2568 i)) h_step_hyp_63174 (fun i => le_of_eq (by ring)) det_eq_lem_278
  refine tendsto_nhds_unique matrix_linear_mem_lem_64 (((tendsto_log_eq_lem_38 core_arithmetic_eq_lem_15176 hw int h_step_hyp_63174 det_eq_lem_278 det_eq_lem_278).add
    (tendsto_log_eq_lem_38 hv' hw convex_measure_eq_lem_2568 h_step_hyp_63174 det_eq_lem_278 det_eq_lem_278)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ConvexMeasureOrderNs4.convex_measure_eq_lem_6352 S.d (int i) (convex_measure_eq_lem_2568 i) ((steps i).abs_eq_lem_1500 (steps' i) hi), add_div]

theorem CoreArithmeticNs42.convex_measure_eq_lem_1404 (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), IsConvexMeasureLePred70 (y i) (y' i)) (z : S.X) : S.convexMeasureDef_440 (x ⊞ x') z = S.convexMeasureDef_440 x z + S.convexMeasureDef_440 x' z := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := S.witt_subspace_eq_of_mvpoly_poly_lem_350 (witt_subspace_eq_lem_2346 (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.convex_measure_le_lem_8 a x) atTop (𝓝 x) := fun x =>
    (S.tendsto_eq_lem_298 x).comp tendsto_natCast_atTop_atTop
  have point := (witt_subspace_eq_of_mvpoly_poly_lem_350.cont_eq_lem_224.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.convex_measure_le_lem_8 a x ⊞ S.convex_measure_le_lem_8 a x') atTop (𝓝 (x ⊞ x')) :=
    (ConvexMeasureNs1358.convex_measure_le_of_cont_lem_2.tendsto (x, x')).comp (f := fun a : ℕ => (S.convex_measure_le_lem_8 a x, S.convex_measure_le_lem_8 a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (witt_subspace_eq_of_mvpoly_poly_lem_350.tendsto_eq_lem_414 box point)
    (((witt_subspace_eq_of_mvpoly_poly_lem_350.tendsto_eq_lem_414 (clip x) point).add (witt_subspace_eq_of_mvpoly_poly_lem_350.tendsto_eq_lem_414 (clip x') point)).congr fun a =>
      (convex_measure_eq_lem_2620 h h' hc z a).symm)

private theorem log_prime_prop_of_sum_lem_2 (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem tendsto_log_prime_eventually_lem : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.tendsto_log_eventually_lem_8.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem WittSubspaceNs282.tendsto_log_prime_eq_lem (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.matrixPrimeDef_8 ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.logPrimeSumDef T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto_eq_lem_214 R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', tendsto_log_prime_eventually_lem (S := S)] with i hi hi' one
  have sup := S.d.matrix_card_le_lem_2 (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (log_prime_prop_of_sum_lem_2 _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem WittSubspaceNs282.convex_measure_le_lem_1680 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') : 0 ≤ S.logPrimeSumDef T T' :=
  ge_of_tendsto (h.tendsto_log_prime_eq_lem h') ((tendsto_log_prime_eventually_lem (S := S)).mono fun _ one =>
    div_nonneg (log_prime_prop_of_sum_lem_2 _ _) (by linarith))

private theorem WittSubspaceNs282.tendsto_eq_lem_104 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') :
    Tendsto (fun i => S.d.logPrimeSumDef_4 (S.convexMeasureDef_852 T i) (S.convexMeasureDef_852 T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.matrix_linear_le_lem_12 (T ⊔ T') + S.matrix_linear_le_lem_12 (T ⊓ T') - S.matrix_linear_le_lem_12 T - S.matrix_linear_le_lem_12 T' - S.logPrimeSumDef T T')) := by
  refine ((((((h.abs_eq_lem_14 h').tendsto_eq_lem_156.add (h.convex_measure_prop_lem_8 h').tendsto_eq_lem_156).sub h.tendsto_eq_lem_156).sub h'.tendsto_eq_lem_156).sub
    (h.tendsto_log_prime_eq_lem h'))).congr' ?_
  filter_upwards [S.convex_measure_eventually_lem_86] with i one
  rw [convexMeasureDef_852, convexMeasureDef_852, ConvexMeasureOrderNs4.log_prime_sum_eq_lem_6 S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem convex_measure_le_lem_1386 (le : T' ≤ T) (i : ℕ) : IsConvexMeasureLePred70 (S.convexMeasureDef_852 T i) (S.convexMeasureDef_852 T' i) :=
  ((ConvexMeasureOrderNs4.convex_measure_le_lem_2244 _ _).convex_measure_eq_lem_126 _).abs_eq_lem_1500 ((ConvexMeasureOrderNs4.convex_measure_le_lem_2244 _ _).convex_measure_eq_lem_126 _) (ConvexMeasureOrderNs4.sum_lt_lem_162 (le i))

theorem WittSubspaceNs282.convex_measure_le_lem_3336 (h : S.WittSubspaceNs282 T) (h' : S.WittSubspaceNs282 T') (z : S.X) :
    S.ArtinGaloisNs2456 z T + S.ArtinGaloisNs2456 z T' + S.logPrimeSumDef T T' ≤ S.ArtinGaloisNs2456 z (T ⊔ T') + S.ArtinGaloisNs2456 z (T ⊓ T') := by
  have col := core_arithmetic_prop_of_tendsto_lem_20 (c := 1) witt_subspace_eq_lem_2346.1 rfl (S.matrixLinearDef_14.ν (P₀ R) z) h.convex_measure_eq_lem_4712 h'.convex_measure_eq_lem_4712
    (fun i => (one_mul (S.lam i)).symm ▸ convex_measure_eq_lem_1978 T i) (fun i => (one_mul (S.lam i)).symm ▸ convex_measure_eq_lem_1978 T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_eq_lem_104 h')
  rw [witt_subspace_eq_lem_2346.2, one_mul, h.convex_measure_eq_lem_6016 h'] at col
  have chain := (h.abs_eq_lem_14 h').convex_measure_eq_lem_4712.convex_measure_eq_lem_1404 (h.convex_measure_prop_lem_8 h').convex_measure_eq_lem_4712 (.of_forall (convex_measure_le_lem_1386 inf_le_sup)) z
  change S.convexMeasureDef_440 _ z + S.convexMeasureDef_440 _ z - S.convexMeasureDef_440 _ z ≤ _ at col
  simp only [ArtinGaloisNs2456]
  linarith

theorem tensorLiouvilleDef_6 (S : ConvexMeasureNs30 R) : S.matrixLinearDef_14.CoreArithmeticNs3364 := by
  intro u u' ξ val_fld_48 x z hu hu' e
  have size : R.matrix_linear_le_lem_4 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact witt_subspace_eq_lem_2346.2
  have wittSubspaceDef_534 : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R → (𝔡 : ℝ) = (CoreArithmeticNs226.inf u).depth R →
      (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.inf u)).ν (ξ • z)) =
        S.logDef_82 (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h_ne_zero_hyp_392 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h_ne_zero_hyp_392 ▸ hu.2.2 u rfl)).ne'
    rw [S.witt_subspace_eq_of_log_lem (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) witt_subspace_eq_lem_2346.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h_ne_zero_hyp_392, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (CoreArithmeticNs226.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h_ne_zero_hyp_392
  lift (CoreArithmeticNs226.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with h_step_hyp_59578 h_step_hyp_34270
  rw [h_ne_zero_hyp_392, h_step_hyp_34270]
  refine (wittSubspaceDef_534 ξ 𝔡 hu h_ne_zero_hyp_392).trans (Eq.trans ?_ (wittSubspaceDef_534 val_fld_48 h_step_hyp_59578 hu' h_step_hyp_34270).symm)
  rw [show ξ * 𝔡 = val_fld_48 * h_step_hyp_59578 by exact_mod_cast e]

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
