module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Matrix.MatrixDetIdealLe3
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Metric.DistNnrealEq8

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

variable {D}

theorem aux_sym_4155 : D.auxDef_261.aux_sym_92 ≤ (D.cur.k * D.aux_sym_7877.D₁ + D.cur.err) / (D.cur.k * D.aux_sym_7877.aux_sym_998) := by
  have hA : 0 ≤ D.aux_sym_7877.aux_sym_998 := le_trans g.fld_2271.le D.aux_sym_7877.fld_529
  have h1 := S.res.le_of_nnreal_lem_83 D.cur.D.aux_sym_228 D.cur.k D.aux_sym_7877.aux_sym_998.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.aux_sym_4155 (by positivity))

variable (D) in
theorem le_of_dist_nnreal_lem_10 (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728) (D.aux_sym_7877.aux_sym_998.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    aux_sym_2804 D.auxDef_261 ^ 2 ≤ aux_sym_2804 (S.aux_sym_27 x) ^ 2 + (aux_sym_2804 (S.aux_sym_27 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : aux_sym_2804 D.auxDef_261 = aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q) / ((D.cur.k : ℝ) * (D.aux_sym_7877.aux_sym_998.toNNReal : ℝ)) := by
    rw [aux_sym_2505.auxDef_261, aux_sym_5890.eq_of_nnreal_lem_68, aux_sym_5890.aux_eq_lem_10174 _ _ hq]
  have h_step_23599 : aux_sym_2804 (S.aux_sym_27 x) = aux_sym_2804 x := (S.res.aux_eq_lem_3563 x).2
  rw [hξ, h_step_23599]
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hβ : 0 < g.β := g.fld_2271
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_37854 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ h_step_5902
  have h_step_30459 : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ)) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_37854.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h1 : aux_sym_2804 (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728) ≤ aux_sym_2804 (D.aux_sym_7877.aux_sym_998.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold aux_sym_2804
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728) (D.aux_sym_7877.aux_sym_998.toNNReal • x) 0
    linarith
  rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_eq_lem_14871, h_step_30459] at h1
  push_cast at h1
  have hsq : aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q) ≤ aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728 + |(D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_181| := by
    unfold aux_sym_2804
    rw [← aux_sym_4249.aux_sym_1256.AuxNs57.dist_eq_lem_154 (W := w.W) (D.cur.D.aux_sym_228.aux_sym_347 q)]
    have := dist_triangle (D.cur.D.aux_sym_228.aux_sym_347 q) (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728 0
    rw [dist_comm (D.cur.D.aux_sym_228.aux_sym_347 q) (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728] at this
    linarith
  have hF0 : 0 ≤ aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [h_step_30459]
  have hc0 : 0 ≤ aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728 := dist_nonneg
  have aux_sym_1930 : 0 ≤ aux_sym_2804 x := dist_nonneg
  generalize aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q) = F at hsq hF0 ⊢
  generalize aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_2728 = c at hsq h1 hc0
  generalize (D.cur.D.aux_sym_228.aux_sym_347 q).aux_sym_181 = μ at hsq hm
  generalize aux_sym_2804 x = n at h1 aux_sym_1930 ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.aux_sym_7877.aux_sym_998 = A at h_step_5902 h_step_37854 h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have h_step_37699 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_step_30001 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_step_5902 he0.le
  have h_step_53124 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) h_step_30001
  generalize (sc.T ^ 9)⁻¹ = e at he0 h_step_37699 he1 h_step_30001 h_step_53124
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left h_step_53124 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), h_step_37699]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have h_step_2030 : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left h_step_2030 (by positivity : 0 ≤ (K * A) ^ 2)]

theorem le_of_number_field_log_lem_2 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) :
    aux_sym_2804 D.auxDef_261 ^ 2 ≤ aux_sym_2804 (S.aux_sym_27 x) ^ 2 + (aux_sym_2804 (S.aux_sym_27 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.aux_sym_7877.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.le_of_dist_nnreal_lem_10 _ hq x (D.cur.number_field_log_fld u hu hh V₀ h_step_47763 hpr x hx)

theorem aux_le_lem_236 (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ)) D.aux_sym_7877.V x) :
    aux_sym_2804 D.auxDef_261 ^ 2 ≤ aux_sym_2804 (S.aux_sym_27 x) ^ 2 + (aux_sym_2804 (S.aux_sym_27 x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.le_of_dist_nnreal_lem_10 _ hq x (D.cur.fld_2814 x hx)

end aux_sym_2505

end aux_sym_10207.AuxNs316
