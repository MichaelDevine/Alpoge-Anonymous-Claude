module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGalois1838
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq
public import Proofs.ArtinGalois.ConvexMeasureNs1894SumLt90
public import Proofs.ArtinGalois.ArtinGaloisNs1098ArtinGalois1956
public import Proofs.ArtinGalois.ArtinGaloisNs2142ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1036
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sum_eq_of_zmod_lem_6 {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    core_arithmetic_iff_lem_206 b (-x) = -core_arithmetic_iff_lem_206 b x + ∑ j, (q : ℤ) • b j := by
  simp only [AnalyticZeroFree.Field.core_arithmetic_iff_lem_206]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have core_arithmetic_eq_lem_15176 : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [core_arithmetic_eq_lem_15176, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem artin_galois_le_lem_2800 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} (R : ArtinGaloisNs36 w sc c B)
    {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (hz : card_abs_prod_le_lem (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.matrix_linear_exists_lem_470 a q (fun o => -X o)) (R.matrix_linear_exists_lem_470 a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (fun _ : towerBound => ())) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.prodPUnit (convexMeasureDef_696 w.D q)).symm
  have hX' : MatrixLinearNs1134 (fun o => -X o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.neg (convexMeasureDef_696 w.D q))
  have hU : MatrixLinearNs1134 (fun _ : towerBound => ()) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hXZ
  have hH : H (fun _ : towerBound => ()) ≤ sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.artinGaloisDef_1058 1 X o +
      ∑ j, (q : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) ≤ sc.τ / 8 := by
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) hz
    intro o ho
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    apply ho
    change AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (-X o) = -1 * AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) + ∑ j, (q : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j
    rw [sum_eq_of_zmod_lem_6 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o) coeff_ne_zero_of_val_lem, neg_one_mul]
  have h := R.convex_measure_le_of_abs_zmod_lem hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) hpr
  simpa only [convex_measure_eq_zero_lem_312, convex_measure_eq_lem_2852] using h

theorem artin_galois_exists_lem_76 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (e : ℕ) (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)),
    MatrixLinearNs1134 X → card_abs_prod_le_lem (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.exp_eventually_lem_18.1
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by norm_num) hcR
  have h_step_hyp_6868 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_hyp_55652
  have polynomial_rings_eq_lem_496 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_le_hyp_10894
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.prop_fld_1228
    simp only [SchemesCurvesNs564.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.core_arithmetic_le_lem_6742
    have deriv_coeff_nat_deg_le_lem_6 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have IsConvexMeasureExistsPred82 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_mem_hyp_1430 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_mem_hyp_2592 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_eq_hyp_8288 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ polynomial_rings_eq_lem_496.le
    rwa [inv_mul_cancel₀ polynomial_rings_eq_lem_496.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have h_le_hyp_1200 : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have norm_le_lem_540 : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have matrix_linear_le_lem_796 : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at matrix_linear_le_lem_796; exact absurd matrix_linear_le_lem_796 (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, matrix_linear_le_lem_796]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 himp).trans ?_
  refine (AnalyticZeroFree.Field.MatrixLinearNs2174.sum_exists_lem_184 _ _).trans ?_
  have hj : ∀ j, card_abs_prod_le_lem (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have h_step_hyp_25760 : MatrixLinearNs1134 (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := MatrixLinearNs1134.comp hX (convex_measure_prop_of_surj_lem_8 _ hs)
      have h2 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_step_hyp_25760 (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_lt_hyp_2004 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_le_hyp_11730
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (h_mem_hyp_2592.trans h_le_hyp_1200)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_8288 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem artin_galois_prop_lem_1912 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e)
    (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
    (hU : MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.IsArtinGaloisPropPred54 (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : MatrixLinearNs1134 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := ArtinGaloisNs2142.artin_galois_eq_lem_7572 E r e X Y H T core_arithmetic_eq_of_has_deriv_lem_2 h0
  let f : convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e))) ≃
      convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 4) × convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → convexMeasureDef_696 E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact ArtinGaloisNs1098.artin_galois_prop_lem_1956 E _ _ T (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hp f)

theorem artin_galois_eq_lem_10468 (E : SchemesCurvesNs564 L) {r e : ℕ} (core_arithmetic_eq_of_has_deriv_lem_2 : r ≤ e) (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : towerBound) :
    E.tensor_liouville_le_lem_2 r (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.tensor_liouville_le_lem_2 r (fun ω j => -X ω j) o := by
  have h_eq_hyp_7690 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ core_arithmetic_eq_of_has_deriv_lem_2) _
  funext j
  conv_lhs => rw [ArtinGaloisNs1206.zmod_eq_lem_760]
  simp only [SchemesCurvesNs564.zmodDef_134]
  rw [ArtinGaloisNs1098.polynomial_rings_eq_lem_36 h_eq_hyp_7690, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1036

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem card_le_lem_480 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : ConvexMeasureNs884 L) (b : ι → ConvexMeasureNs884 L)
      (X : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : towerBound → convexMeasureDef_696 E.w.D (E.P ^ e))
      (H H' : towerBound → convexMeasureDef_696 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → towerBound → convexMeasureDef_696 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.ArtinGaloisNs1154 m s₀ (E.P ^ e) → E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 2) → E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.ArtinGaloisNs1154 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.ArtinGaloisNs1154 m (b z) (E.P ^ e)) →
      E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₀ → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (b z)) →
      E.SchemesCurvesNs40 m r (E.P ^ e) → E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 4) →
      MatrixLinearNs1134 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
          (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_hyp_16080⟩ := SchemesCurvesNs564.card_le_lem_912 (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := ArtinGaloisNs1036.artin_galois_exists_lem_76 (L := L)
  obtain ⟨c₃, he⟩ := ConvexMeasureNs1894.artin_galois_le_lem_3332 (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ core_arithmetic_eq_of_has_deriv_lem_2 _ hF0 h_step_hyp_12506 _ h_step_hyp_10686
    h_step_hyp_11026 h_step_hyp_14068 hR1 hRb hS val_fld_1558 hU => ?_⟩
  have hc : 1 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have h_step_hyp_57416 : E.ArtinGaloisNs1154 m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_step_hyp_10686.2.2.2.2⟩
  have hS2 : E.SchemesCurvesNs40 m r (E.P ^ e * E.Υ ^ 2) := ArtinGaloisNs1098.artin_galois_prop_lem_1920 E hS val_fld_1558
  have hJ1 := ArtinGaloisNs1098.artin_galois_prop_lem_1752 E core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have hJ2 := ArtinGaloisNs1036.artin_galois_prop_lem_1912 E core_arithmetic_eq_of_has_deriv_lem_2 X Y H H' T hU
  have h_step_hyp_22070 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 s₁ s₀ b i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_step_hyp_10686
    · exact h_step_hyp_57416
    · exact h_step_hyp_11026 z
  have h_step_hyp_58886 : ∀ i, E.ArtinGaloisNs1154 m (ArtinGaloisNs1098.artinGaloisDef_1592 s₁ s₀ b i)
      (ArtinGaloisNs1098.matrixMatrixDef_250 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_step_hyp_10686
    · exact h_step_hyp_12506
    · exact h_step_hyp_11026 z
  have h1 : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
      (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m s₁ s₀ b _ _ _ _ _ T h_step_hyp_22070 hJ1, ArtinGaloisNs1098.artin_galois_eq_lem_10606 E m s₁ s₀ b _ _ _ _ _ T h_step_hyp_58886 hJ2]
    refine h_step_hyp_16080 E (hE.mono (by omega)) m r _ _ _ _ _ (ArtinGaloisNs1098.card_le_of_matrix_lem_2 E hcard) h_step_hyp_22070 h_step_hyp_58886 ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact h_step_hyp_14068
      · exact hRb z
    · rintro (_ | _ | z)
      · exact val_fld_1558
      · exact val_fld_1558
      · exact hS
    · rintro (_ | _ | z)
      · exact val_fld_1558
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.core_arithmetic_lt_lem_244
      have h0 : ∀ o, E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e)
          (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact ArtinGaloisNs1036.artin_galois_eq_lem_10468 E core_arithmetic_eq_of_has_deriv_lem_2 X H' o
        · rfl
      have h_deriv_hyp_28 : (fun o => E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e)
          (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.tensor_liouville_le_lem_2 r (ArtinGaloisNs1098.absDef_552 (q := fun _ => E.P ^ e) (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [h_deriv_hyp_28]
      simp only [card_abs_prod_le_lem, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := ArtinGaloisNs1036.artin_galois_le_lem_2800 E.ℛ hc (ArtinGaloisNs1098.artin_galois_prop_lem_3100 E h_step_hyp_12506) h_step_hyp_12506.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
      (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_606 E.S _ _).trans ?_
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ _ (E.zmodDef_134 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
    (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))
    (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 s₁ _ (E.mvpoly_poly_deriv_exists_lem_52 (E.zmodDef_134 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.matrix_linear_exists_lem_470 s₀ _ X ⊞₂ E.artinGaloisDef_332 b (fun _ => E.P ^ e) T))]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs764

end
