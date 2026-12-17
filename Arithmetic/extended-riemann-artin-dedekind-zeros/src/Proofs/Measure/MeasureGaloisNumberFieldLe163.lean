module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Measure.MeasurableMeasureIntegrable129
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs316.MeasureGaloisNs13

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

theorem log_le_lem_376 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ aux_sym_9572
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos aux_sym_4786
  push_cast at h3
  nlinarith

theorem le_of_matrix_det_lem (x : OnePoint (aux_sym_7243 p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = aux_sym_439 x) {Γ : Type} (Z : aux_sym_1797 → Γ) (aux_sym_5944 : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : AuxNs2652 y (auxDef_5197 sc g)) (hdy : dist y (D.lo.toNNReal • aux_sym_9505 w.W Z) ≤ 3)
    (h_step_9445 : D.cur.k * (D.lo * D.aux_sym_7877.aux_sym_998 * m) - 2 * D.cur.err ≤
      D.cur.D.aux_sym_228.matrixDef_241 (toF g₀) y (auxDef_5197 sc g))
    (hOr : S.res.aux_sym_83 D.cur.D.aux_sym_228 x (2 * auxDef_5197 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ AuxNs4528.aux_sym_281 x (t • D.aux_sym_7528 Z) D.auxDef_261 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.fld_1772
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_10953 : 1 ≤ g.β := by
    obtain ⟨-, -, h_step_49283, -⟩ := D.aux_sym_7415.1.2
    exact le_trans (one_le_pow₀ (by linarith)) h_step_49283
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_47831 : 0 < D.aux_sym_7877.aux_sym_998 := by linarith
  have h_step_11548 : 1 ≤ D.lo := h_step_10953.trans D.aux_sym_4805
  have h_step_54627 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.aux_sym_7528 Z) (S.res.auxDef_6224 y) ≤ 3 := by
    have hF : D.aux_sym_7528 Z = S.res.auxDef_6224 (aux_sym_9505 w.W Z) := rfl
    rw [hF, ← aux_sym_5890.eq_of_nnreal_lem_449]
    exact (S.res.dist_le_lem_162 _ _).trans (by rw [dist_comm]; exact hdy)
  have aux_sym_10268 := aux_sym_5890.le_of_matrix_det_lem_44 (Z := S.res) D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal hg₀ hgx hy hw
    (le_refl (2 * auxDef_5197 sc g)) hOr
  have h_step_13461 : 6 * aux_sym_2804 (S.res.auxDef_9229 D.cur.D.aux_sym_228) ≤ 2 * D.cur.err := by
    rw [S.res.aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.aux_sym_7458]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) h_step_47831
  have h_step_1806 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
    have h_step_31637 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have h_step_45916 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← h_step_31637]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [aux_sym_2505.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h3 := D.cur.aux_sym_6813
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have aux_sym_10106 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have h_step_32047 : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ≥0) : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_47831.le
  have h_step_50089 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ h_step_54627.le
  have h_step_7688 : D.lo * m - D.o ≤ AuxNs4528.aux_sym_281 x (D.lo.toNNReal • D.aux_sym_7528 Z) D.auxDef_261 := by
    refine le_trans ?_ aux_sym_10268
    rw [h_step_32047, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.aux_sym_7877.aux_sym_998) = D.cur.k * (D.lo * D.aux_sym_7877.aux_sym_998 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with h_step_4881
  have h_step_49871 : 0 < lo' := by rw [← NNReal.coe_pos, h_step_50089]; exact h_step_54627
  set s : ℝ≥0 := t / lo' with h_step_2211
  have hs1 : s ≤ 1 := by
    rw [h_step_2211, div_le_one h_step_49871, ← NNReal.coe_le_coe, h_step_50089]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ h_step_49871.ne'
  have hcc := aux_sym_10033.AuxNs4528.aux_lem_17396 D.auxDef_261 x 0 (lo' • D.aux_sym_7528 Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [aux_sym_10020.AuxNs3948.eq_of_nnreal_lem_538 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← h_step_50089, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h_step_28023 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [aux_sym_2505.o]; have := g.fld_2271; positivity
  have hm := mul_le_mul_of_nonneg_left h_step_7688 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have aux_sym_7858 : s * D.o ≤ D.o := mul_le_of_le_one_left hE h_step_28023
  have aux_sym_755 : (1 - (s : ℝ)) * 0 + s * AuxNs4528.aux_sym_281 x (lo' • D.aux_sym_7528 Z) D.auxDef_261 = s * AuxNs4528.aux_sym_281 x (lo' • D.aux_sym_7528 Z) D.auxDef_261 := by ring
  rw [aux_sym_755] at hcc
  linarith

end aux_sym_10207.AuxNs316.MeasureGaloisNs13
