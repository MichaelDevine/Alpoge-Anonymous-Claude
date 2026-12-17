module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs15
public import Proofs.Matrix.MatrixDetIdealLe
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.General.AuxEqLemmas43
public import Proofs.Metric.DistNnrealEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2596

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305.AuxNs6869

theorem aux_le_lem_2247 {t a X N e ε k Or s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hk : 0 < k) (hX : 0 ≤ X)
    (hN : 0 ≤ N) (h_step_35558 : |N / k - a * X| ≤ ε) (he : e ≤ ε) (h1 : 3 * ε ≤ a * s) (h2 : 2 * ε ^ 2 ≤ a ^ 2 * s) :
    t * X ^ 2 - t * (X + 1) * s - t * Or / (k * a ^ 2) ≤ t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) := by
  set F := N / k with hF
  have hF0 : 0 ≤ F := div_nonneg hN hk.le
  obtain ⟨hl, hu⟩ := abs_le.mp h_step_35558
  have h_step_51493 : 0 ≤ a * X := mul_nonneg ha.le hX
  have hsq : (a * X) ^ 2 - 3 * ε * (a * X) - 2 * ε ^ 2 ≤ F ^ 2 - ε * F := by
    nlinarith [mul_nonneg h_step_51493 (by linarith : 0 ≤ F - a * X + ε), sq_nonneg (F - a * X - ε / 2), sq_nonneg ε]
  have heF : F ^ 2 - ε * F ≤ F ^ 2 - e * F := by nlinarith [mul_nonneg hF0 (sub_nonneg.mpr he)]
  have h3 : 3 * ε * (a * X) ≤ a * s * (a * X) := mul_le_mul_of_nonneg_right h1 h_step_51493
  have h_step_7688 : a ^ 2 * (X ^ 2 - (X + 1) * s) ≤ F ^ 2 - e * F := by nlinarith
  have heq : t * (N ^ 2 / k - Or - e * N) / (k * a ^ 2) = t * (F ^ 2 - e * F) / a ^ 2 - t * Or / (k * a ^ 2) := by
    rw [hF]; field_simp; ring
  have hleft : t * X ^ 2 - t * (X + 1) * s = t * (a ^ 2 * (X ^ 2 - (X + 1) * s)) / a ^ 2 := by
    field_simp
  rw [heq, hleft]
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_7688 ht) (sq_nonneg a)
  linarith

theorem aux_le_lem_9338 {β a T : ℝ} (hβ : 0 < β) (h_step_29591 : β ≤ a) (hT : 100 ≤ T) :
    3 * (β / T ^ 9 + β / T ^ 100) ≤ a * T ^ (-8 : ℤ) ∧ 2 * (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ a ^ 2 * T ^ (-8 : ℤ) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hβ h_step_29591
  rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  set u := (T ^ 8)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_256 : β / T ^ 9 = β * u / T := by rw [hu]; field_simp
  have h_step_46337 : β / T ^ 9 ≤ a * u / 100 := by
    rw [h_step_256, div_le_div_iff₀ aux_sym_4786 (by norm_num)]
    have : β * 100 ≤ a * T := mul_le_mul h_step_29591 hT (by norm_num) ha.le
    nlinarith
  have h_step_40367 : β / T ^ 100 ≤ β / T ^ 9 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have hε0 : 0 ≤ β / T ^ 9 + β / T ^ 100 := by positivity
  have hε : β / T ^ 9 + β / T ^ 100 ≤ a * u / 50 := by linarith
  have hau : 0 ≤ a * u := by positivity
  refine ⟨by linarith, ?_⟩
  have hsq : (β / T ^ 9 + β / T ^ 100) ^ 2 ≤ (a * u / 50) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  have h_step_22072 : u ^ 2 ≤ u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h_step_22072 (sq_nonneg a)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem le_of_nnreal_lem_162 {Or : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ))
      D.aux_sym_7877.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.aux_sym_7877.aux_sym_998) :
    t * aux_sym_2804 (w.auxDef_6224 p x) ^ 2 - t * (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.aux_sym_7877.aux_sym_998 ^ 2) ≤
      AuxNs4528.aux_sym_281 OnePoint.infty (t • w.auxDef_6224 p x) D.auxDef_261 := by
  have hβ : 0 < g.β := g.fld_2271
  have h_step_5902 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le hβ D.aux_sym_7877.fld_529
  have ha₀ : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ≥0) : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_5902.le
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_6640 : (1 : ℝ) < sc.T ^ 60 := one_lt_pow₀ (by linarith) (by norm_num)
  have hk : 2 ≤ D.cur.k := by
    rw [D.cur.hk]; exact Nat.lt_ceil.mpr (by exact_mod_cast aux_sym_6640)
  have h_step_53081 : (0 : ℝ) < D.cur.k := by exact_mod_cast (by omega : 0 < D.cur.k)
  set aux_sym_7426 : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0] with hgm
  have aux_sym_6395 : aux_sym_7426.det = 1 := by simp [hgm, Matrix.det_fin_two]
  have hgx : aux_sym_7426.map p.1.ι = aux_sym_439 (OnePoint.infty : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hgm, aux_sym_439]
  have hz : aux_sym_1536 (toF aux_sym_7426 : Matrix (Fin 2) (Fin 2) L) = (-1, 0) := by
    simp [hgm, aux_sym_1536, toF]
  have hoff : D.cur.D.aux_sym_10349 (aux_sym_1536 (toF aux_sym_7426 : Matrix (Fin 2) (Fin 2) L)) := by
    rw [hz]
    refine ⟨by simp, fun v => ?_⟩
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, D.cur.hg v, toF, auxDef_653]
  have hR : ∀ v, D.cur.D.R v ≤ D.aux_sym_7877.R₀ := fun v => (D.cur.hR v).le
  have aux_sym_1386 : 2 * (D.aux_sym_7877.R₀ + 3) ≤ max (2 * (D.aux_sym_7877.R₀ + 3)) (2 * auxDef_5197 sc g) := le_max_left _ _
  have aux_sym_5010 : 2 * auxDef_5197 sc g ≤ max (2 * (D.aux_sym_7877.R₀ + 3)) (2 * auxDef_5197 sc g) := le_max_right _ _
  have h_step_37723 : t ≤ D.aux_sym_7877.aux_sym_998.toNNReal := by rw [← NNReal.coe_le_coe, ha₀]; exact ht
  have key := (w.res p).le_of_matrix_det_lem_8 (Φ := w.auxDef_6224 p x) D.cur.D hk hR D.aux_sym_7877.aux_sym_998.toNNReal aux_sym_6395 hgx hoff aux_sym_1386
    (hOr _ aux_sym_5010) le_rfl h_step_37723
  have hf : D.cur.D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF aux_sym_7426 : Matrix (Fin 2) (Fin 2) L)) = D.cur.D.aux_sym_228.aux_sym_347 (1, 0) := by
    rw [hz, show ((-1 : L), (0 : L)) = (-1 : L) • ((1 : L), (0 : L)) by simp,
      aux_sym_9833.aux_eq_lem_576 D.cur.D _ (by norm_num)]
  have aux_sym_8036 : ((1 : L), (0 : L)) ≠ 0 := by simp
  have h_step_24901 : aux_sym_2804 ((w.res p).auxDef_9229 D.cur.D.aux_sym_228) = aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) := (w.res p).aux_eq_lem_10174 _ aux_sym_8036
  rw [hf, h_step_24901, ha₀] at key
  have hinf := D.cur.fld_2814 x hx
  have h_step_47938 := D.cur.mean (1, 0) aux_sym_8036
  have h_step_35470 : (((D.cur.k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (D.cur.k : ℝ)⁻¹ := by simp
  have aux_sym_1538 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.aux_sym_228.aux_sym_347 (1, 0)).aux_sym_2728) ≤
      g.β / sc.T ^ 100 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, h_step_35470, dist_comm, aux_sym_4249.aux_sym_1256.AuxNs57.dist_eq_lem_154, inv_mul_le_iff₀ h_step_53081]
    calc _ ≤ D.cur.k * g.β / sc.T ^ 100 := h_step_47938
      _ = _ := by ring
  have hd : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) (D.aux_sym_7877.aux_sym_998.toNNReal • x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have := dist_triangle ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0))
      ((D.cur.k : ℝ≥0)⁻¹ • (D.cur.D.aux_sym_228.aux_sym_347 (1, 0)).aux_sym_2728) (D.aux_sym_7877.aux_sym_998.toNNReal • x)
    linarith
  have he1 : dist ((w.res p).auxDef_6224 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0))) (D.aux_sym_7877.aux_sym_998.toNNReal • w.auxDef_6224 p x) ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have hs : D.aux_sym_7877.aux_sym_998.toNNReal • w.auxDef_6224 p x = (w.res p).auxDef_6224 (D.aux_sym_7877.aux_sym_998.toNNReal • x) :=
      ((w.res p).eq_of_nnreal_lem_449 _ _).symm
    rw [hs]
    exact (AuxStruct6.aux_lem_20003 w.toAuxStruct6 p _ _).trans hd
  have hx0 : aux_sym_2804 x = aux_sym_2804 (w.auxDef_6224 p x) := (AuxStruct6.aux_eq_lem_3563 w.toAuxStruct6 p x).2.symm
  have h_step_35558 : |aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) / D.cur.k - D.aux_sym_7877.aux_sym_998 * aux_sym_2804 (w.auxDef_6224 p x)| ≤
      g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
    have h0 := abs_dist_sub_le ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) (D.aux_sym_7877.aux_sym_998.toNNReal • x) 0
    have e1 : dist ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) 0 = aux_sym_2804 (D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) / D.cur.k := by
      change aux_sym_2804 ((D.cur.k : ℝ≥0)⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (1, 0)) = _
      rw [aux_sym_10020.aux_eq_lem_14871, h_step_35470]; ring
    have e2 : dist (D.aux_sym_7877.aux_sym_998.toNNReal • x) 0 = D.aux_sym_7877.aux_sym_998 * aux_sym_2804 (w.auxDef_6224 p x) := by
      change aux_sym_2804 (D.aux_sym_7877.aux_sym_998.toNNReal • x) = _
      rw [aux_sym_10020.aux_eq_lem_14871, ha₀, hx0]
    rw [e1, e2] at h0
    exact h0.trans hd
  obtain ⟨h1, h2⟩ := aux_le_lem_9338 hβ D.aux_sym_7877.fld_529 hT
  refine le_trans ?_ key
  exact aux_le_lem_2247 t.2 h_step_5902 h_step_53081 (aux_sym_6881 _) (aux_sym_6881 _) h_step_35558 he1 h1 h2

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2596
