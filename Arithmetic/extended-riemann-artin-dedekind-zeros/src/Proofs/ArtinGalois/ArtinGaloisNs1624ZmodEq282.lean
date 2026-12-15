module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ConvexMeasure.ConvexMeasureNs324SumExists78
public import Proofs.ArtinGalois.ArtinGaloisNs798ZmodZmodLe
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_282 (E : SchemesCurvesNs564 L) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound) (j : E.w.D) :
    E.tensor_liouville_le_lem_2 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, artin_galois_eq_lem_6138]

theorem artin_galois_le_lem_3506 (E : SchemesCurvesNs564 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ val_fld_588 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem card_le_lem_42 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 1) {m r q : ℕ} (hs : E.SchemesCurvesNs40 m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) ≤ E.sc.T := by linarith
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hW := E.exp_eventually_lem_18.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have h_mem_hyp_2884 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have h_mem_hyp_3552 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ h_mem_hyp_3552 (by have := hE.1; omega)).trans hW.2.2.2.1
  have h_le_hyp_814 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [SchemesCurvesNs564.Υ, Nat.cast_pow]; exact E.prop_fld_1228
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast h_step_hyp_29356
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have h_le_hyp_15048 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have h_step_hyp_57772 : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have polynomial_rings_le_lem_1128 : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_814 2
    linarith
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have h_eq_hyp_322 : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have mvpoly_poly_eq_lem_1986 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have polynomial_rings_eq_lem_4406 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul h_mem_hyp_2884 h_step_hyp_57772 (by positivity) (le_trans (by positivity) h_mem_hyp_2884)
    have polynomial_rings_eq_lem_3516 : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg val_fld_2864 (by linarith [E.sc.artin_galois_le_lem_1846] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ val_fld_5822 (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_prod_le_hyp_18 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos h_prod_le_hyp_18 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
  have h_le_hyp_8702 : 0 ≤ E.sc.τ := le_trans (by positivity) h_mem_hyp_2884
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem matrix_linear_eq_lem_76 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SchemesCurvesNs40 m r (q i)) → E.IsArtinGaloisPropPred54 X →
      ∃ CombinatoricsGraphNs270 : ι → towerBound → convexMeasureDef_696 E.w.D E.top, E.IsArtinGaloisPropPred54 CombinatoricsGraphNs270 ∧
        ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (CombinatoricsGraphNs270 i) o ≠ E.tensor_liouville_le_lem_2 r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have h_eq_hyp_5682 := artin_galois_le_lem_3506 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : MatrixLinearNs1134 (fun o i => X i o) := hX
  obtain ⟨Ê, h_step_hyp_59994, h_eq_hyp_3334⟩ := ConvexMeasureNs324.card_zmod_ne_lem_4 (E.P ^ r) q X hk hX'
  have h_step_hyp_34696 : MatrixLinearNs1134 (fun ω => ((fun i => Ê i ω), ())) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_59994 (Equiv.prodPUnit (ι → convexMeasureDef_696 E.w.D (E.P ^ r))).symm
  obtain ⟨CombinatoricsGraphNs270, hXs, hres⟩ := ArtinGaloisNs798.combinatorics_graph_exists_lem_296 E r h_eq_hyp_5682 Ê (fun _ => ()) h_step_hyp_34696
  refine ⟨CombinatoricsGraphNs270, CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.tensor_liouville_le_lem_2 r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (zmod_eq_lem_282 E r (X i) o)
  simp only [h1]
  exact (h_eq_hyp_3334 i).trans (card_le_lem_42 E hE (hs i))

theorem sum_le_of_matrix_lem_4 (E : SchemesCurvesNs564 L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (CombinatoricsGraphNs270 : Option μ → towerBound → convexMeasureDef_696 E.w.D E.top) (hG : G = 1 ∨ G = IsMatrixNePred2 μ) (hX : E.IsArtinGaloisPropPred54 CombinatoricsGraphNs270) :
    E.IsArtinGaloisPropPred54 (fun i ω => ∑ j, G i j • CombinatoricsGraphNs270 j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.tensor_liouville_le_lem_2 r (fun ω => ∑ j, G i j • CombinatoricsGraphNs270 j ω) = E.matrixDef_884 G r CombinatoricsGraphNs270 i := by
  classical
  let F : (Option μ → convexMeasureDef_696 E.w.D E.top) →+ (Option μ → convexMeasureDef_696 E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, SchemesCurvesNs564.IsMatrixNePred2, Fintype.sum_option]
      | some k => simp [F, SchemesCurvesNs564.IsMatrixNePred2, Fintype.sum_option, ite_smul]
  have hX' : MatrixLinearNs1134 (fun o i => CombinatoricsGraphNs270 i o) := hX
  refine ⟨MatrixLinearNs1134.comp hX' (convex_measure_prop_of_surj_lem_8 F hF), fun r hr i => ?_⟩
  have h_eq_hyp_5682 := artin_galois_le_lem_3506 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ h_eq_hyp_5682
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : towerBound → convexMeasureDef_696 E.w.D E.top) (o : towerBound) (j : E.w.D), E.tensor_liouville_le_lem_2 r Y o j = g (Y o j) := by
    intro Y o j
    show E.tensor_liouville_le_lem_2 r Y o j = ZMod.cast (Y o j)
    rw [zmod_eq_lem_282, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, SchemesCurvesNs564.matrixDef_884, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1624

end
