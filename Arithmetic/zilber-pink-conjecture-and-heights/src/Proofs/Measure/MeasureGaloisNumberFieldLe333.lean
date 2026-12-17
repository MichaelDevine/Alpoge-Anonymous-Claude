module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs15
public import Proofs.Measure.MeasurableMeasureIntegrable169
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasurableMeasureIntegrable129
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Topology.FilterContinuousDistEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1984

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : aux_sym_360 L} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem le_of_nnreal_lem_137 {Or : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_92 - D.o - Or / (D.cur.k * D.aux_sym_7877.aux_sym_998) ≤ AuxNs4528.aux_sym_281 OnePoint.infty (t • D.aux_sym_7528 D.Y) D.auxDef_261 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans D.aux_sym_7415.1.2.2.2.1
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_47831 : 0 < D.aux_sym_7877.aux_sym_998 := by linarith
  have h_step_11548 : 1 ≤ D.lo := h_step_10953.trans D.aux_sym_4805
  have h_step_54627 : 0 < D.lo := by linarith
  have h_step_21650 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.aux_sym_6003
  have h_step_43569 : 0 ≤ Or :=
    ((w.res p).aux_le_lem_9833 D.cur.D.aux_sym_228 OnePoint.infty (2 * auxDef_5197 sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (aux_sym_8728 w.D (aux_sym_4014 (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < aux_sym_4014 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.aux_sym_7877.log_card_fld_3 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : aux_sym_297 (fun o => (fun x => aux_sym_1850 (w.aux_decl_33 1) x) (D.Y o) ≠ D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [aux_sym_1069.aux_eq_zero_lem_86 (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, h_step_9445⟩ := D.cur.fld_2706 D.lo h_step_11548 h_step_21650 (aux_sym_8728 w.D (aux_sym_4014 (.inr ()))) hcard D.Y
    (D.aux_sym_7877.fld_499 _) (fun x => aux_sym_1850 (w.aux_decl_33 1) x) hpr ∅ (by simp) (by simp)
  rw [AuxNs1682.aux_eq_lem_12014 D D.lo h_step_54627.le le_rfl] at h_step_9445
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, aux_sym_439]
  have aux_sym_3576 : toF (𝔽 := L) g₀ = aux_sym_439 (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, aux_sym_439]
  have hw : dist (D.lo.toNNReal • D.aux_sym_7528 D.Y) ((w.res p).auxDef_6224 y) ≤ 3 := by
    have hF : D.aux_sym_7528 D.Y = (w.res p).auxDef_6224 (aux_sym_9505 w.W D.Y) :=
      (aux_eq_lem_6944 w.toAuxStruct6 p (D.aux_sym_7877.fld_499 (.inr ())).1).symm
    rw [hF, ← aux_sym_5890.eq_of_nnreal_lem_449]
    exact ((w.res p).dist_le_lem_162 _ _).trans (by rw [dist_comm]; exact hdy)
  have aux_sym_10268 := aux_sym_5890.le_of_matrix_det_lem_44 (Z := w.res p) D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal hg₀ hgx hy hw
    (le_refl (2 * auxDef_5197 sc g)) (hOr _ le_rfl)
  rw [aux_sym_3576] at aux_sym_10268
  have h_step_13461 : 6 * aux_sym_2804 ((w.res p).auxDef_9229 D.cur.D.aux_sym_228) ≤ 2 * D.cur.err := by
    rw [(w.res p).aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.aux_sym_7458]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_step_47831
  have h_step_1806 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
    have h_step_31637 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_step_45916 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_step_31637]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
            have aux_sym_4786 : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk h_step_5902 h_step_45916 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) h_step_45916) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
            rw [aux_sym_2505.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h3 := D.cur.aux_sym_6813
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have aux_sym_10106 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have h_step_50089 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_step_54627.le
  have h_step_32047 : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ≥0) : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_47831.le
  have h_step_7688 : D.lo * D.sumDef_92 - D.o - Or / (D.cur.k * D.aux_sym_7877.aux_sym_998) ≤
      AuxNs4528.aux_sym_281 OnePoint.infty (D.lo.toNNReal • D.aux_sym_7528 D.Y) D.auxDef_261 := by
    refine le_trans ?_ aux_sym_10268
    rw [h_step_32047, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.sumDef_92 * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) = D.cur.k * (D.lo * D.aux_sym_7877.aux_sym_998 * D.sumDef_92) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_step_4881
  have h_step_49871 : 0 < lo' := by rw [← NNReal.coe_pos, h_step_50089]; exact h_step_54627
  set s : ℝ≥0 := t / lo' with h_step_2211
  have hs1 : s ≤ 1 := by
    rw [h_step_2211, div_le_one h_step_49871, ← NNReal.coe_le_coe, h_step_50089]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_step_49871.ne'
  have hcc := aux_sym_10033.AuxNs4528.aux_lem_17396 D.auxDef_261 OnePoint.infty 0 (lo' • D.aux_sym_7528 D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_step_50089, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_step_28023 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
    have : 0 ≤ D.o := by
      simp only [aux_sym_2505.o]; have := g.fld_2271; positivity
    have : 0 ≤ Or / (D.cur.k * D.aux_sym_7877.aux_sym_998) := div_nonneg h_step_43569 hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left h_step_7688 hs0
  have e2 : (s : ℝ) * (D.lo * D.sumDef_92 - D.o - Or / (D.cur.k * D.aux_sym_7877.aux_sym_998)) =
      t * D.sumDef_92 - s * (D.o + Or / (D.cur.k * D.aux_sym_7877.aux_sym_998)) := by rw [← hsr]; ring
  rw [e2] at hm
  have aux_sym_7858 : s * (D.o + Or / (D.cur.k * D.aux_sym_7877.aux_sym_998)) ≤ D.o + Or / (D.cur.k * D.aux_sym_7877.aux_sym_998) :=
    mul_le_of_le_one_left hE h_step_28023
  have aux_sym_755 : (1 - (s : ℝ)) * 0 + s * AuxNs4528.aux_sym_281 OnePoint.infty (lo' • D.aux_sym_7528 D.Y) D.auxDef_261 =
      s * AuxNs4528.aux_sym_281 OnePoint.infty (lo' • D.aux_sym_7528 D.Y) D.auxDef_261 := by ring
  rw [aux_sym_755] at hcc
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1984
