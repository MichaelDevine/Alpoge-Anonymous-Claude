module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs682Lift
public import Proofs.ArtinGalois.ArtinGaloisNs2036ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs36ZmodIff8
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1726
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinGaloisNs2036

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem matrix_linear_eq_lem_6056 (E : SchemesCurvesNs564 L) (hcR : 2 ≤ E.matrixDef_284) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hW := E.exp_eventually_lem_18.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_exp_hyp_66 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_hyp_3552 hcR).trans hW.2.2.2.1
  have h_le_hyp_3136 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_mem_hyp_3552) h_exp_hyp_66
  have h_le_hyp_12376 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_le_hyp_15214 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_hyp_3136 (by norm_num)).trans h_le_hyp_12376
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ h_mem_hyp_3552 (by norm_num)
  have h_step_hyp_55652 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.core_arithmetic_le_lem_6742) _
    exact_mod_cast (h1.le.trans h2)
  have h_step_hyp_60940 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_step_hyp_38728 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_step_hyp_38728 (h_exp_hyp_66.trans h_le_hyp_15214) (by positivity) E.sc.core_arithmetic_lt_lem_244.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.artin_galois_le_lem_1846]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.artin_galois_le_lem_1846], h_le_hyp_15214, h_le_hyp_3136⟩

theorem artin_galois_le_lem_934 {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_step_hyp_14214 : 16 * d ≤ τ * Υ) (h_le_hyp_814 : 1 ≤ Υ)
    (hq : 0 < q) (h_mem_hyp_2082 : q - Ω ≤ p) (hp : 0 ≤ p) (h_le_hyp_7324 : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left h_mem_hyp_2082 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right h_step_hyp_14214 hp
  have matrix_linear_eq_lem_9940 : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have matrix_linear_eq_lem_662 : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left h_le_hyp_7324 hτ.le
  linear_combination e1 + e2 / 16 + matrix_linear_eq_lem_9940 / 16 + matrix_linear_eq_lem_662 / 16

theorem artin_galois_le_lem_3046 {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_step_hyp_14214 : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (primeSpectrumIdealPrimeDef : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left primeSpectrumIdealPrimeDef hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right h_step_hyp_14214 hq
  have matrix_linear_eq_lem_662 : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + matrix_linear_eq_lem_662 / 16

theorem abs_le_lem_1646 {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (h_le_hyp_15048 : 0 ≤ lo) (h_le_hyp_814 : 100 ≤ Υ) (polynomial_rings_eq_lem_3176 : y * Υ ^ 2 ≤ q)
    (h_mem_hyp_2082 : q - Ω ≤ p) (h_le_hyp_7324 : p * Υ ^ 2 ≤ q) (hq : 0 < q) (h_ne_zero_hyp_572 : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have h_lt_hyp_598 : 0 ≤ Υ := by linarith
    have h_le_hyp_13288 : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo h_lt_hyp_598) hy
      exact this.trans polynomial_rings_eq_lem_3176
    have h_step_hyp_57772 : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right h_le_hyp_13288 h_lt_hyp_598
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right h_mem_hyp_2082 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + h_le_hyp_7324 + f2
    exact le_of_mul_le_mul_right (e1.trans e2) h_step_hyp_57772
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, h_le_hyp_15048⟩)
    linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1726

namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2336
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinGaloisNs2036 ArtinGaloisNs1726

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem artin_galois_ne_lem_150 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsArtinGaloisLePred38 m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q), E.SchemesCurvesNs40 m r q →
        q * E.Υ ≤ E.top → MatrixLinearNs1134 X →
        ∃ Y : towerBound → convexMeasureDef_696 E.w.D E.top, MatrixLinearNs1134 Y ∧ card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r X o) ≤ E.sc.τ / 16 ∧
          dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := ArtinGaloisNs682.witt_subspace_prop_lem_2 (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm h_mem_hyp_2948 hmn ha hr hRT q _ X hs h_le_hyp_1200 hX
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ val_fld_588 (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.matrixDef_284 := hE.1
  have h_le_hyp_13712 : E.ConvexMeasureSitesNs2 7 := hE.mono (by omega)
  have h_lt_hyp_182 : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.core_arithmetic_le_lem_6742) r
  haveI : NeZero (E.P ^ r) := ⟨h_lt_hyp_182.ne'⟩
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
    exact_mod_cast hr.trans (h_step_hyp_20874.trans (Nat.le_ceil _))
  obtain ⟨h_step_hyp_14214, h_step_hyp_24846, h_le_hyp_15214, h_le_hyp_3136⟩ := matrix_linear_eq_lem_6056 E (by omega) hZT
  have h_le_hyp_11730 : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have h_le_hyp_6376 : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have h_le_hyp_5766 : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_hyp_1200
  obtain ⟨Ω, h_step_hyp_61076⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have h_step_hyp_31284 : Ω ≤ q := h_step_hyp_61076 ▸ Nat.mul_div_le q _
  have h_mem_hyp_2082 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q h_lt_hyp_182
    rw [h_step_hyp_61076]; linarith
  have h_ne_zero_hyp_572 : 0 < Ω := h_step_hyp_61076 ▸ Nat.mul_pos h_lt_hyp_182 (Nat.div_pos h_le_hyp_6376 h_lt_hyp_182)
  have h_dvd_hyp_260 : E.P ^ r ∣ Ω := h_step_hyp_61076 ▸ Dvd.intro _ rfl
  have h_le_hyp_12256 : Ω ≤ E.top := h_step_hyp_31284.trans h_le_hyp_5766
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have h_le_hyp_13848 : Ω * M ≤ E.top := h_step_hyp_22732 ▸ Nat.mul_div_le _ _
  have h_lt_hyp_84 : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top h_ne_zero_hyp_572
    rw [h_step_hyp_22732]; linarith
  have prop_fld_1538 : 0 < M := h_step_hyp_22732 ▸ Nat.div_pos h_le_hyp_12256 h_ne_zero_hyp_572
  haveI : NeZero Ω := ⟨h_ne_zero_hyp_572.ne'⟩
  haveI : NeZero M := ⟨prop_fld_1538.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos h_ne_zero_hyp_572 prop_fld_1538).ne'⟩
  have h_dvd_hyp_246 : E.P ^ r ∣ E.top := pow_dvd_pow _ h_eq_hyp_5682
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_le_hyp_3104 : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast h_mem_hyp_2082
    linarith
  have h_le_hyp_9004 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_le_hyp_5468 : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast h_le_hyp_1200
  have h_le_hyp_11972 : (Ω : ℝ) ≤ q := by exact_mod_cast h_step_hyp_31284
  have h_le_hyp_12080 : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast h_lt_hyp_84
    linarith
  have h_step_hyp_592 : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_lt_hyp_598 : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have h_le_hyp_14078 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    artin_galois_le_lem_934 core_arithmetic_exists_lem_828 E.sc.core_arithmetic_lt_lem_244 h_step_hyp_14214 (by linarith) hqr h_le_hyp_3104 h_le_hyp_14078 h_le_hyp_9004
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    artin_galois_le_lem_3046 core_arithmetic_exists_lem_828 E.sc.core_arithmetic_lt_lem_244 h_step_hyp_14214 hqr.le h_step_hyp_592 (h_le_hyp_12080.trans h_le_hyp_11972) h_le_hyp_5468
  have h_step_hyp_61948 : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    abs_le_lem_1646 h_le_hyp_15214 (by linarith) h_step_hyp_24846 hs.1 h_le_hyp_3104 h_le_hyp_9004 hqr (Nat.cast_nonneg _)
  have h_le_hyp_10526 : ConvexMeasureNs1540 E.w E.sc m q :=
    artin_galois_prop_lem_2236 E h_le_hyp_13712 (Nat.pos_of_ne_zero (NeZero.ne q)) h_le_hyp_5766 (h_step_hyp_61948.trans h_le_hyp_11972)
  have h_eq_hyp_5608 : ConvexMeasureNs1540 E.w E.sc m Ω := artin_galois_prop_lem_2236 E h_le_hyp_13712 h_ne_zero_hyp_572 h_le_hyp_12256 h_step_hyp_61948
  have h_le_hyp_8644 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ prop_fld_1538
  have h_step_hyp_50478 : ConvexMeasureNs1540 E.w E.sc m (Ω * M) :=
    artin_galois_prop_lem_2236 E h_le_hyp_13712 (Nat.mul_pos h_ne_zero_hyp_572 prop_fld_1538) h_le_hyp_13848 (h_step_hyp_61948.trans (by exact_mod_cast h_le_hyp_8644))
  have h_ne_hyp_24 : ConvexMeasureNs1540 E.w E.sc m E.top :=
    artin_galois_prop_lem_2236 E h_le_hyp_13712 (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (h_step_hyp_61948.trans (by exact_mod_cast h_le_hyp_12256))
  obtain ⟨h_step_hyp_44734, _, _, f₁, hf₁⟩ := ArtinGaloisNs36.CardStruct44 (D := E.w.D) h_step_hyp_31284
  obtain ⟨h_step_hyp_59700, _, _, f₂, hf₂⟩ := ArtinGaloisNs36.CardStruct6 (D := E.w.D) h_le_hyp_13848
  obtain ⟨G, hG, hind⟩ := ArtinGaloisNs36.artin_galois_eq_lem_1820 (fun _ : Fin 1 => X) (fun _ => hX.1)
    (h_step_hyp_44734 × (convexMeasureDef_696 E.w.D M × (h_step_hyp_59700 × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))))
  have h_eq_hyp_1560 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X G) :=
    ConvexMeasureNs506.matrix_linear_prop_of_lin_indep_zmod_lem_2 hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (ConvexMeasureNs506.core_arithmetic_eq_lem_17244 G))
  have h_step_hyp_57062 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X (fun o => (G o).1)) (fun o => (G o).2)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1560 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨h_step_hyp_25850, h_eq_hyp_5926⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) h_step_hyp_57062
  set IsAbsLePred26 : towerBound → convexMeasureDef_696 E.w.D Ω := fun o => f₁ (X o) (G o).1 with h_le_hyp_14208
  set V : towerBound → convexMeasureDef_696 E.w.D M := fun o => (G o).2.1 with hV
  set H : towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r) := fun o => (G o).2.2.2 with hH
  have h_step_hyp_49106 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (ArtinGaloisNs682.lift IsAbsLePred26 V) (fun o => (G o).2.2.1)) H) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_25850 ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (artinGaloisDef_1398 E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨h_step_hyp_61560, h_eq_hyp_7634⟩ := hf₂ (ArtinGaloisNs682.lift IsAbsLePred26 V) (fun o => (G o).2.2.1) H h_step_hyp_49106
  set abelianHeightsDef_156 : towerBound → convexMeasureDef_696 E.w.D E.top := fun o => f₂ (ArtinGaloisNs682.lift IsAbsLePred26 V o) (G o).2.2.1 with h_step_hyp_25070
  have h_step_hyp_11862 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 IsAbsLePred26 H)) := by
    let e : convexMeasureDef_696 E.w.D Ω × (convexMeasureDef_696 E.w.D M × (h_step_hyp_59700 × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) ≃
        (convexMeasureDef_696 E.w.D M × (convexMeasureDef_696 E.w.D Ω × convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r))) × h_step_hyp_59700 :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o => (G o).2.2.1) (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_25850 e)
  have h_step_hyp_996 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsAbsLePred26 H) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_11862
  have h_step_hyp_54332 : MatrixLinearNs1134 IsAbsLePred26 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_996
  have hLU : MatrixLinearNs1134 (ArtinGaloisNs682.lift IsAbsLePred26 V) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_49106)
  have h_step_hyp_1108 : MatrixLinearNs1134 abelianHeightsDef_156 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_61560
  set CombinatoricsGraphNs270 : towerBound → convexMeasureDef_696 E.w.D E.top := E.zmodDef_134 r IsAbsLePred26 H E.top with hXs
  have h_step_hyp_21228 : MatrixLinearNs1134 CombinatoricsGraphNs270 := artin_galois_prop_lem_1558 E r h_eq_hyp_5682 h_dvd_hyp_260 IsAbsLePred26 H h_step_hyp_996
  have h_step_hyp_61256 : IsConvexMeasureEqPred184 CombinatoricsGraphNs270 (mvpoly_poly_eq_lem_28 IsAbsLePred26 H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.tensor_liouville_le_lem_2 r IsAbsLePred26 ω j = E.tensor_liouville_le_lem_2 r IsAbsLePred26 ω' j := fun j => by rw [artin_galois_eq_lem_202, artin_galois_eq_lem_202, h1]
    funext j
    simp only [CombinatoricsGraphNs270, SchemesCurvesNs564.zmodDef_134, hres j, h2]
  have hres : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r CombinatoricsGraphNs270 o ≠ E.tensor_liouville_le_lem_2 r X o) ≤ E.sc.τ / 16 := by
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (fun o coeff_ne_zero_of_val_lem => ?_)).trans (h_eq_hyp_5926.trans hA)
    by_contra hc
    push_neg at hc
    exact coeff_ne_zero_of_val_lem ((artin_galois_eq_lem_506 E r h_eq_hyp_5682 IsAbsLePred26 H o).trans (artin_galois_eq_lem_10150 E r IsAbsLePred26 X o hc))
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hm, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ha⟩
  have hc1 : 1 ≤ E.matrixDef_284 := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.core_arithmetic_lt_lem_244]
  have det_norm_ne_zero_lem_8 : dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a Ω IsAbsLePred26) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans (E.ℛ.artin_galois_le_lem_2136 hc1 core_arithmetic_prop_lem_2528 h_le_hyp_10526 h_eq_hyp_5608 hX h_step_hyp_54332 ?_)
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (fun o coeff_ne_zero_of_val_lem => ?_)).trans (h_eq_hyp_5926.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact coeff_ne_zero_of_val_lem (artin_galois_eq_lem_8790 E X IsAbsLePred26 o (fun j => (hc j).symm))
  have polynomial_rings_exists_lem_226 : dist (E.core_arithmetic_le_lem_14 a (Ω * M) (ArtinGaloisNs682.lift IsAbsLePred26 V)) (E.core_arithmetic_le_lem_14 a E.top abelianHeightsDef_156) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans (E.ℛ.artin_galois_le_lem_2136 hc1 core_arithmetic_prop_lem_2528 h_step_hyp_50478 h_ne_hyp_24 hLU h_step_hyp_1108 ?_)
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (fun o coeff_ne_zero_of_val_lem => ?_)).trans (h_eq_hyp_7634.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact coeff_ne_zero_of_val_lem (artin_galois_eq_lem_8790 E _ abelianHeightsDef_156 o (fun j => (hc j).symm))
  have hstop : E.SchemesCurvesNs40 m r E.top := ⟨hs.1.trans (by exact_mod_cast h_le_hyp_5766), hs.2.1.trans h_le_hyp_5766, Or.inr rfl⟩
  have h_mem_hyp_2456 := hRT hstop abelianHeightsDef_156 H h_step_hyp_61560
  have h_step_hyp_53542 : MatrixLinearNs1134 (E.artin_galois_prop_of_card_lem_82 r abelianHeightsDef_156 H) := artin_galois_prop_lem_1558 E r h_eq_hyp_5682 h_dvd_hyp_246 abelianHeightsDef_156 H h_step_hyp_61560
  have h_step_hyp_7688 : dist (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r abelianHeightsDef_156 H)) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.core_arithmetic_le_of_prime_lem_46 _ _).trans (E.ℛ.artin_galois_le_lem_2136 hc1 core_arithmetic_prop_lem_2528 h_ne_hyp_24 h_ne_hyp_24 h_step_hyp_53542 h_step_hyp_21228 ?_)
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 (fun o coeff_ne_zero_of_val_lem => ?_)).trans (h_eq_hyp_7634.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.tensor_liouville_le_lem_2 r abelianHeightsDef_156 o = E.tensor_liouville_le_lem_2 r IsAbsLePred26 o :=
      (artin_galois_eq_lem_10150 E r abelianHeightsDef_156 (ArtinGaloisNs682.lift IsAbsLePred26 V) o hc).trans (artin_galois_eq_lem_4086 E r h_dvd_hyp_260 IsAbsLePred26 V o)
    have h_step_hyp_50286 : E.artin_galois_prop_of_card_lem_82 r abelianHeightsDef_156 H o = CombinatoricsGraphNs270 o := by
      funext j
      simp only [CombinatoricsGraphNs270, SchemesCurvesNs564.artin_galois_prop_of_card_lem_82, SchemesCurvesNs564.zmodDef_134, hr']
    exact coeff_ne_zero_of_val_lem (by simp only [Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, h_step_hyp_50286])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := artin_galois_le_lem_1034 E (by omega) hZT
  have matrix_linear_eq_lem_6442 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := artin_galois_le_lem_1034 E (by omega) hZT
  have h_le_hyp_14548 : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_eq_hyp_3334 : dist (E.core_arithmetic_le_lem_14 a (Ω * M) (ArtinGaloisNs682.lift IsAbsLePred26 V)) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.core_arithmetic_le_lem_14 a (Ω * M) (ArtinGaloisNs682.lift IsAbsLePred26 V)) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270)
        ≤ dist (E.core_arithmetic_le_lem_14 a (Ω * M) (ArtinGaloisNs682.lift IsAbsLePred26 V)) (E.core_arithmetic_le_lem_14 a E.top abelianHeightsDef_156) +
            dist (E.core_arithmetic_le_lem_14 a E.top abelianHeightsDef_156) (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r abelianHeightsDef_156 H)) +
            dist (E.core_arithmetic_le_lem_14 a E.top (E.artin_galois_prop_of_card_lem_82 r abelianHeightsDef_156 H)) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := artin_galois_le_lem_2464 h_le_hyp_14548 k₁
  have hcan := hC E (hE.mono (by omega)) m a hm h_mem_hyp_2948 hmn ha Ω M E.top h_eq_hyp_5608 h_step_hyp_50478 h_ne_hyp_24 h_le_hyp_13848 IsAbsLePred26 V H CombinatoricsGraphNs270 h_step_hyp_11862 h_step_hyp_61256
    h_step_hyp_21228 h_eq_hyp_3334
  refine ⟨CombinatoricsGraphNs270, h_step_hyp_21228, hres, ?_⟩
  have h3 := artin_galois_le_lem_2464 h_le_hyp_14548 k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270) ≤ dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a Ω IsAbsLePred26) + dist (E.core_arithmetic_le_lem_14 a Ω IsAbsLePred26) (E.core_arithmetic_le_lem_14 a E.top CombinatoricsGraphNs270) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2336

end
