module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564MatrixDetLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs
public import Proofs.ConvexMeasure.ConvexMeasureNs1714ConvexMeasureBij

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1800

namespace ArtinGaloisNs738

theorem card_le_lem_992 (E : SchemesCurvesNs564 L) {κ : ℕ} (h_step_hyp_2238 : E.ConvexMeasureSitesNs2 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.matrixDef_284 := h_step_hyp_2238.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := h_step_hyp_2238.2.1
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hW := E.exp_eventually_lem_18.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_exp_hyp_66 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ h_mem_hyp_3552 (by omega : 2 ≤ E.matrixDef_284)).trans hW.2.2.2.1
  have h_le_hyp_12376 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_le_hyp_4426 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h_exp_hyp_66 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans h_le_hyp_12376
  have h_step_hyp_38728 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_lt_hyp_598 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) h_le_hyp_4426
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.core_arithmetic_le_lem_6742) _
    exact_mod_cast (h1.le.trans h2)
  have h_le_hyp_15070 : E.Z ≤ E.sc.T :=
    (le_self_pow₀ val_fld_588 (by omega : κ + 2 ≠ 0)).trans hZT
  have h_step_hyp_60940 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans h_le_hyp_15070
  have h_sqrt_le_hyp_14 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ val_fld_588 (by omega : κ ≤ κ + 2)).trans hZT
  have h_eq_hyp_7790 : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.artin_galois_le_lem_1846]
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_le_hyp_3106 : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul h_step_hyp_60940 h_sqrt_le_hyp_14 h_le_hyp_3106 (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul h_step_hyp_38728 h_le_hyp_4426 (by positivity) (le_trans (by positivity) h_step_hyp_38728)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have polynomial_rings_le_lem_1128 : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have polynomial_rings_le_lem_1056 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) polynomial_rings_le_lem_1128
    have polynomial_rings_exists_lem_148 : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have matrix_linear_lt_lem_352 : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have matrix_linear_eq_lem_12402 : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ h_lt_hyp_598 (by norm_num)]
  nlinarith

theorem sum_eq_of_matrix_lem_174 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (h_step_hyp_22854 : ∀ i j, G i j = 0 ∨ G i j = 1) {mvpoly_poly_tot_deg_eq_lem_10 : ι → ℕ} [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)]
    (Y : ι → towerBound → convexMeasureDef_696 E.w.D E.top) (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (i : ι) (ω : towerBound)
    (h : ∀ c, (Y i ω c).val + ∑ l, mvpoly_poly_tot_deg_eq_lem_10 l < E.top) :
    E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_486 E G Y X' i) ω =
      1 * E.w.artinGaloisDef_1058 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X' l ω) := by
  have zmodDef_48 : ∀ c, ((ArtinGaloisNs2074.matrixDef_486 E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, mvpoly_poly_tot_deg_eq_lem_10 l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases h_step_hyp_22854 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : ArtinGaloisNs2074.matrixDef_486 E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold ArtinGaloisNs2074.matrixDef_486
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases h_step_hyp_22854 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h_step_hyp_22854 i l with hg | hg <;> simp [hg]
  simp only [AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, zmodDef_48, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end ArtinGaloisNs738

theorem matrix_det_card_eq_zero_lem : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (mvpoly_poly_tot_deg_eq_lem_10 i)]
      [∀ i, NeZero (h_step_hyp_62858 i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (mvpoly_poly_tot_deg_eq_lem_10 i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
      (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) → (∀ i, h_step_hyp_62858 i * E.Υ ≤ mvpoly_poly_tot_deg_eq_lem_10 i) → (∀ i, mvpoly_poly_tot_deg_eq_lem_10 i * E.Υ ≤ E.top) →
      MatrixLinearNs1134 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H)
          (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l)) i) o ≠
          1 * E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_102 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 _ _ X D H hcard hr h_step_hyp_22854 diff_det_eq_of_matrix_lem_6 h_eq_hyp_7576 h_step_hyp_56208 h_step_hyp_14240 hqX hU i
  classical
  have h_card_lt_hyp := ArtinGaloisNs738.card_le_lem_992 E hE
  have h_step_hyp_53834 := ArtinGaloisNs1362.matrix_det_le_lem_36 E r G mvpoly_poly_tot_deg_eq_lem_10 h_step_hyp_62858 X D H hr diff_det_eq_of_matrix_lem_6 h_step_hyp_56208 hU
  have hL : MatrixLinearNs1134 (fun ω i => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω) := (convex_measure_iff_lem_102.1 h_step_hyp_53834).1
  have h_eq_hyp_4546 : MatrixLinearNs1134 (ArtinGaloisNs2074.matrixDef_102 E G r D H i) :=
    ((convex_measure_iff_lem_316 (E := fun i ω => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, MatrixLinearNs1134 (fun ω => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω c) := fun c =>
    ((convex_measure_iff_lem_316 (E := fun c ω => ArtinGaloisNs2074.matrixDef_102 E G r D H i ω c)).1 h_eq_hyp_4546).1 c
  set K : ℕ := ∑ l, mvpoly_poly_tot_deg_eq_lem_10 l with h_step_hyp_56920
  have h_eq_hyp_534 : ∀ ω, (E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_486 E G (ArtinGaloisNs2074.matrixDef_102 E G r D H)
      (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l)) i) ω ≠
        1 * E.w.artinGaloisDef_1058 1 (ArtinGaloisNs2074.matrixDef_102 E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (ArtinGaloisNs2074.matrixDef_102 E G r D H i ω c).val := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hno
    push_neg at hno
    apply coeff_ne_zero_of_val_lem
    refine ArtinGaloisNs738.sum_eq_of_matrix_lem_174 E G h_step_hyp_22854 (ArtinGaloisNs2074.matrixDef_102 E G r D H) (fun l => ArtinGaloisNs2074.computable_eq_lem_108 (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_lt_hyp_598 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_ne_hyp_184 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (mvpoly_poly_tot_deg_eq_lem_10 l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (mvpoly_poly_tot_deg_eq_lem_10 l : ℝ) * E.Υ := by rw [h_step_hyp_56920]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop h_lt_hyp_598]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ card_abs_prod_le_lem (fun ω => ∃ c : E.w.D, E.top - K ≤ (ArtinGaloisNs2074.matrixDef_102 E G r D H i ω c).val) :=
        ConvexMeasureNs72.convex_measure_iff_lem_124 h_eq_hyp_534
    _ ≤ ∑ c : E.w.D, card_abs_prod_le_lem (fun ω => E.top - K ≤ (ArtinGaloisNs2074.matrixDef_102 E G r D H i ω c).val) :=
        ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1714.sum_exists_lem_126 _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left h_ne_hyp_184 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := h_card_lt_hyp

end ArtinGaloisNs1800

end ArtinDedekindLSeries.SchemesCurvesNs564

end
