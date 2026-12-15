module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGaloisNe
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

namespace ConvexMeasureNs620

theorem artin_galois_le_lem_704 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_600 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_704 u v _

theorem witt_subspace_eq_of_zmod_lem_30 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 fun o (_ : Unit) => E o := by
  have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem artin_galois_eq_lem_4920 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x : X) :
    (core_arithmetic_prop_lem_1546 Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [convex_measure_eq_lem_4108 Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem card_le_lem_272 (hc : 1 ≤ c) {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) :
    w.ArtinGaloisNs846 sc.ω ∧ w.artinGaloisDef_1328 ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, -⟩, ⟨⟨-, -, h_step_hyp_55652, hlo, -, -, -, -⟩, h_step_hyp_55688, prop_fld_2202⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_le_hyp_7092 : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T := h_le_hyp_7092.trans prop_fld_2202
  have h4 : 4 * w.artinGaloisDef_1328 ≤ sc.T := by
    rcases le_or_gt w.artinGaloisDef_1328 25 with h | h
    · linarith
    · have h2 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 (by linarith)
  have h_le_hyp_10306 : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ h_le_hyp_5008 hc).trans hlo)
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_le_hyp_4868 : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul h_mem_hyp_2884 h_le_hyp_10306 (by linarith) sc.core_arithmetic_lt_lem_244.le
  exact ⟨h_step_hyp_55688.2.1, h_card_hyp_30, by linarith, by linarith⟩

end ConvexMeasureNs620

theorem artin_galois_le_lem_3748 (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : ConvexMeasureNs884 L}
    (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X')
    (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X o ≠ w.artinGaloisDef_1058 1 X' o) ≤ sc.τ / 2) :
    dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, h_card_hyp_30, h_le_hyp_4162, h_le_hyp_3136⟩ := ConvexMeasureNs620.card_le_lem_272 hc ha
  have hn : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.artin_galois_le_lem_1846]
  have t1 := R.prop_fld_2346 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.prop_fld_2346 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [ConvexMeasureNs620.artin_galois_eq_lem_4920] at t1 t2
  have hτ := sc.core_arithmetic_lt_lem_244
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have artin_galois_ne_lem_14 : ∀ P ∈ (CoreArithmeticNs3364.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound →
      ZMod ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n),
      w.IsPrimeZmodPropPred2 P (CoreArithmeticNs3364.depth sc m).n ((CoreArithmeticNs3364.depth sc m).τ / 4) E (fun _ => w.artinGaloisDef_1058 1 X) := by
    intro P hP
    have hPs : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_hyp_49020
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have deriv_coeff_nat_deg_le_lem_6 : (P : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 m
    have h_log_le_hyp_598 : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
    have h_step_hyp_10548 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_eq_hyp_1520 : (P : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_log_le_hyp_598 h_le_hyp_3136
      linarith
    have hPQ : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by exact_mod_cast h_eq_hyp_1520
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11556⟩ := w.card_zmod_eq_of_prime_lem_6 hPs (CoreArithmeticNs3364.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (ConvexMeasureNs620.witt_subspace_eq_of_zmod_lem_30 hX)
    refine ⟨E, h_step_hyp_57612, fun α τ' => (h_le_hyp_11556 α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 core_arithmetic_exists_lem_828
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_4162 h_log_le_hyp_598]
    have matrix_linear_eq_lem_9940 : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_10548 (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have h_exp_le_hyp_62 : ∀ α : Unit, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X o ≠ w.artinGaloisDef_1058 1 X' o) ≤ (CoreArithmeticNs3364.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem (w := w) (sc := CoreArithmeticNs3364.depth sc m) t1 t2 hIn h_card_hyp_30 h_exp_le_hyp_62 artin_galois_ne_lem_14

theorem abelian_heights_le_lem_1032 (sc : CoreArithmeticNs3364) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem artin_galois_le_lem_2136 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q} {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X)
    (hX' : MatrixLinearNs1134 X') (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X o ≠ w.artinGaloisDef_1058 1 X' o) ≤ sc.τ / 2) :
    dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.artin_galois_le_lem_3748 hc ha hq hq' hX hX' h).trans (abelian_heights_le_lem_1032 sc)

theorem artin_galois_prop_of_card_lem_22 {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → ConvexMeasureNs884 L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i))
    (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i)) (hq' : ∀ i, ConvexMeasureNs1540 w sc m (q' i)) {X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)}
    {X' : ∀ i, towerBound → convexMeasureDef_696 w.D (q' i)} (hX : ∀ i, MatrixLinearNs1134 (X i)) (hX' : ∀ i, MatrixLinearNs1134 (X' i))
    (h : ∀ i, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (X i) o ≠ w.artinGaloisDef_1058 1 (X' i) o) ≤ sc.τ / 2) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.polynomial_rings_lt_lem_40
  have hT := sc.artin_galois_le_lem_1846
  calc _ ≤ ∑ i, dist (R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) (R.matrix_linear_exists_lem_470 (a i) (q' i) (X' i)) := ConvexMeasureNs620.sum_le_lem_600 _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.artin_galois_le_lem_3748 hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end ArtinDedekindLSeries.ArtinGaloisNs36
