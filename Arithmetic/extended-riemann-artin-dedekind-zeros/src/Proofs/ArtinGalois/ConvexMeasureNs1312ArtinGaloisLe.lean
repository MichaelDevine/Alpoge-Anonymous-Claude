module

public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt
public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGalois886
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014.ConvexMeasureNs1312
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1716 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs662) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [Local2.CoreArithmeticNs3248.CoreArithmeticNs3722.core_arithmetic_eq_lem_19488 F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem log_card_le_lem_154 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_eq_hyp_4996 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_tendsto_hyp_50 : F.S.N k ≤ E.top :=
    (artin_galois_le_lem_1716 F k hk).trans ((Nat.le_mul_of_pos_right _ h_le_hyp_814).trans F.top_le)
  have val_fld_4070 : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (convexMeasureDef_696 E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have h_log_le_hyp_632 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log val_fld_4070
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_tendsto_hyp_50
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [SchemesCurvesNs564.top]
  have h_log_card_le_hyp_6 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) h_eq_hyp_4996).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_log_le_hyp_616 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_lt_hyp_1888 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_le_hyp_9442 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.prop_fld_1142]
    have core_arithmetic_eq_lem_23628 : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem artin_galois_lt_lem_10 (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ∀ j < F.S.r, ConvexMeasurePermNs E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := CoreArithmeticNs1014.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, h_step_hyp_13302, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_lin_indep_hyp_70 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.prop_fld_1690
    exact this.trans (le_self_pow₀ val_fld_588 (by norm_num))
  have hu := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  have h_step_hyp_48676 : MatrixLinearNs1134 fun ω (i : Fin F.S.r) => F.X.X' i ω := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu
  have hUV := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hu
  have hU : MatrixLinearNs1134 fun ω => F.X.U ω := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have core_arithmetic_eq_lem_1284 : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.prop_fld_866 k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.IsDetNormEqPred)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => convexMeasureDef_696 E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) h_lin_indep_hyp_70)
    (by rw [Fintype.card_fin]; exact h_lin_indep_hyp_70)
    (fun i => ⟨le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, F.prop_fld_1690, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F _, F.val_fld_1712⟩)
    (fun i => ((convex_measure_iff_lem_316 (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((convex_measure_iff_lem_316 (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 h_step_hyp_48676).1 k)
    (fun k => log_card_le_lem_154 E F k k.isLt.le) (fun _ => le_rfl) core_arithmetic_eq_lem_1284
  have heq : wt F j = (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.matrix_linear_exists_lem_470 (F.e ((i : ℕ) + (j + 1))) F.S.IsDetNormEqPred (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.X' k) := by
    unfold wt IsMatrixLinearExistsPred212
    congr 1
    · rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h_step_hyp_13302 (fun i hi => hR _ (by omega))]
      refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (fun i _ => ?_)
      rw [one_smul, IsArtinGaloisLtPred60, dif_pos (hidx i)]
    · rw [ArtinGaloisNs662.artinGaloisDef_1102, CombinatoricsGraphVarNs.convex_measure_eq_lem_336]
      refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014.ConvexMeasureNs1312

end
