module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Measure.MeasureGaloisNumberFieldEq42

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

private theorem aux_eq_lem_8118 : nnrealSumDef_11 sc.n D.aux_sym_7877.b = D.aux_sym_7877.aux_sym_998 * (D.aux_sym_1718 + D.aux_sym_1612) := by
  have h_step_37854 : 0 ≤ D.aux_sym_7877.aux_sym_998 := le_trans g.fld_2271.le D.aux_sym_7877.fld_529
  have hs : ∀ i, integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b i) = D.aux_sym_7877.aux_sym_998 * integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a i) := by
    intro i
    simp only [integralNnrealFinsetDef_3, AuxNs4655.b, NNReal.coe_mul, Real.coe_toNNReal _ h_step_37854, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [nnrealSumDef_11, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [aux_sym_1718, sumDef_92, aux_sym_1612, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

private theorem aux_le_lem_1776 (B : aux_sym_788) (hB : B.Is fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)) :
    aux_sym_2804 (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hTop : B.top w.W = aux_sym_9505 w.W (fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)) := by
    rw [aux_sym_9505, hB]
    rfl
  rw [hTop, aux_eq_lem_12804 hB.aux_decl_367]
  refine (aux_sym_9833.log_card_le_lem_38 hB.aux_decl_367).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_eq_lem_11, w.card_eq_lem_11]
  rcases Nat.eq_zero_or_pos (Fintype.card h_step_41925) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < aux_sym_4014 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card h_step_41925 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.aux_sym_7877.log_card_fld_4.2
    have h2 := (D.aux_sym_7877.log_card_fld_3 (.inr ())).2
    have h3 : Real.log (Fintype.card h_step_41925) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.aux_sym_7877.exp_card_fld
    linarith

variable {D}

theorem aux_le_lem_6281 (B : aux_sym_788) (hB : B.Is fun o => (D.aux_sym_7877.X o, D.aux_sym_7877.T₀ o, D.Y o)) :
    -(D.aux_sym_1718 + D.aux_sym_1612) - D.o / (g.β * sc.T ^ 2) ≤
      aux_sym_6129 D.auxDef_261 (AuxNs4528.aux_sym_2745 (primeDef_6 p.1.P) (S.aux_sym_27 (B.aux_sym_191 w.W))) := by
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hA : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have h_step_54726 : 0 < sc.T ^ 60 := by positivity
  have aux_sym_6142 : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le h_step_54726 hk
  have hneg := D.cur.neg B (aux_le_lem_1776 D B hB)
  have hip := S.res.sum_le_of_nnreal_lem_19 D.cur.D D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal (B.aux_sym_191 w.W)
  rw [Real.coe_toNNReal _ h_step_37854.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos aux_sym_6142 h_step_37854)]
  refine le_trans ?_ hneg
  rw [aux_eq_lem_8118 D]
  have h_step_1806 : D.cur.err ≤ D.o * (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have h_step_38790 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.aux_sym_6813
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left h_step_38790 hb2.le
        have aux_sym_10106 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.aux_sym_7877.aux_sym_998) := by gcongr
  have h_step_45884 : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_step_1806 h_step_45884.le
  have aux_sym_7858 : (-(D.aux_sym_1718 + D.aux_sym_1612) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.aux_sym_7877.aux_sym_998) =
      -(D.cur.k * (D.aux_sym_7877.aux_sym_998 * (D.aux_sym_1718 + D.aux_sym_1612))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
    ring
  rw [aux_sym_7858]
  linarith

end aux_sym_2505

end aux_sym_10207.AuxNs316
