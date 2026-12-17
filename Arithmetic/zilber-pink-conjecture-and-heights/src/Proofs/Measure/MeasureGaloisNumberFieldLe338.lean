module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs17
public import Proofs.Matrix.MatrixDetIdealLe
public import Proofs.Matrix.MatrixDetIdealNeZero2
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Metric.DistNnrealEq8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_350 {a s ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hs : a - ε ≤ s) :
    a ^ 2 - 3 * ε * a - ε ^ 2 / 4 ≤ s ^ 2 - ε * s := by
  by_cases h : a ≤ 3 * ε
  · nlinarith [sq_nonneg (s - ε / 2)]
  · push_neg at h
    have h1 : 0 ≤ s - ε / 2 - (a - 3 * ε / 2) := by linarith
    have h2 : 0 ≤ s - ε / 2 + (a - 3 * ε / 2) := by linarith
    nlinarith [mul_nonneg h1 h2]


theorem aux_eq_lem_3238 (T : ℝ) (n : ℕ) : T ^ (-(n : ℤ)) = T⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem aux_le_lem_3486 {t a F K A e O T β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hT : 100 ≤ T) (hβ : 0 < β)
    (hA : β ≤ A) (hK : T ^ 60 ≤ K) (he : e = β / T ^ 9 + β / T ^ 100) (hO : O = β ^ 2 * T ^ 40)
    (hFa : A * a - e ≤ F / K) :
    t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) ≤ t * (F ^ 2 / K - O - e * F) / (K * A ^ 2) := by
  have h_step_41466 : 0 < T := by linarith
  have h_step_51935 : 0 < A := hβ.trans_le hA
  have h_step_30515 : 0 < K := (pow_pos h_step_41466 60).trans_le hK
  set y := T⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_step_41466
  have hy1 : y ≤ 1 / 100 := by rw [hy, one_div]; exact inv_anti₀ (by norm_num) hT
  have aux_sym_5406 : ∀ n : ℕ, T ^ n = (y ^ n)⁻¹ := fun n => by rw [hy, inv_pow, inv_inv]
  set s := F / (K * A) with h_step_18713
  set ε := e / A with h_step_37050
  have hε0 : 0 ≤ ε := by rw [h_step_37050, he]; positivity
  have hs : a - ε ≤ s := by
    have : (A * a - e) / A ≤ F / K / A := div_le_div_of_nonneg_right hFa h_step_51935.le
    rw [sub_div, mul_div_cancel_left₀ _ h_step_51935.ne', div_div] at this
    exact this
  have aux_sym_4200 : (F ^ 2 / K - O - e * F) / (K * A ^ 2) = s ^ 2 - ε * s - O / (K * A ^ 2) := by
    rw [h_step_18713, h_step_37050]; field_simp; ring
  have hq := aux_le_lem_350 ha hε0 hs
  have h_step_11398 : β / A ≤ 1 := (div_le_one h_step_51935).2 hA
  have hε : ε ≤ 2 * y ^ 9 := by
    have h_step_40367 : y ^ 100 ≤ y ^ 9 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
    have : ε = β / A * (y ^ 9 + y ^ 100) := by
      rw [h_step_37050, he, aux_sym_5406 9, aux_sym_5406 100]; field_simp
    rw [this]
    calc β / A * (y ^ 9 + y ^ 100) ≤ 1 * (y ^ 9 + y ^ 9) := by gcongr
      _ = 2 * y ^ 9 := by ring
  have h_step_27837 : O / (K * A ^ 2) ≤ y ^ 20 := by
    rw [hO, div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hβ.le hA 2
    have h3 : T ^ 40 = y ^ 20 * T ^ 60 := by
      rw [hy]; field_simp
    calc β ^ 2 * T ^ 40 = y ^ 20 * (β ^ 2 * T ^ 60) := by rw [h3]; ring
      _ ≤ y ^ 20 * (A ^ 2 * K) := by gcongr
      _ = y ^ 20 * (K * A ^ 2) := by ring
  have hfin : 3 * ε * a + ε ^ 2 / 4 + O / (K * A ^ 2) ≤ (a + 1) * T ^ (-8 : ℤ) := by
    have h_step_21241 : T ^ (-8 : ℤ) = y ^ 8 := by rw [hy]; exact_mod_cast aux_eq_lem_3238 T 8
    rw [h_step_21241]
    have h_step_35764 : 0 < y ^ 8 := pow_pos hy0 8
    have e1 : 3 * ε * a ≤ 6 * y ^ 9 * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have e2 : 6 * y ^ 9 ≤ y ^ 8 := by
      calc 6 * y ^ 9 = y ^ 8 * (6 * y) := by ring
        _ ≤ y ^ 8 * 1 := mul_le_mul_of_nonneg_left (by linarith) h_step_35764.le
        _ = y ^ 8 := mul_one _
    have aux_sym_7858 : ε ^ 2 / 4 ≤ y ^ 18 := by
      have : ε ^ 2 ≤ (2 * y ^ 9) ^ 2 := pow_le_pow_left₀ hε0 hε 2
      have h4 : (2 * y ^ 9) ^ 2 = 4 * y ^ 18 := by ring
      linarith
    have aux_sym_755 : y ^ 18 ≤ y ^ 8 / 2 := by
      have : y ^ 18 = y ^ 8 * y ^ 10 := by ring
      have h_step_42554 : y ^ 10 ≤ 1 / 2 := by
        calc y ^ 10 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h_step_42554 h_step_35764.le
      linarith
    have aux_sym_6595 : y ^ 20 ≤ y ^ 8 / 2 := by
      have : y ^ 20 = y ^ 8 * y ^ 12 := by ring
      have h12 : y ^ 12 ≤ 1 / 2 := by
        calc y ^ 12 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le (hy1.trans (by norm_num)) (by norm_num)
          _ ≤ 1 / 2 := by rw [pow_one]; linarith
      have := mul_le_mul_of_nonneg_left h12 h_step_35764.le
      linarith
    have aux_sym_8197 : 6 * y ^ 9 * a ≤ y ^ 8 * a := mul_le_mul_of_nonneg_right e2 ha
    linarith
  rw [mul_div_assoc, aux_sym_4200]
  have : a ^ 2 - (a + 1) * T ^ (-8 : ℤ) ≤ s ^ 2 - ε * s - O / (K * A ^ 2) := by linarith
  calc t * a ^ 2 - t * (a + 1) * T ^ (-8 : ℤ) = t * (a ^ 2 - (a + 1) * T ^ (-8 : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this ht

namespace AuxStruct29

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : AuxStruct29 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

theorem aux_sym_4204 : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
  rw [D.cur.hk]; exact Nat.le_ceil _

theorem aux_le_lem_2882 : 2 ≤ D.cur.k := by
  have hT := sc.aux_sym_5686
  have h1 : (2 : ℝ) ≤ sc.T ^ 60 := by
    calc (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ sc.T := hT
      _ = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  exact_mod_cast h1.trans D.aux_sym_4204

theorem aux_eq_lem_9613 (u : 𝓞 L) (v : C) (huv : p.1.ι (D.aux_sym_7877.τ • u) = p.1.ι (D.aux_sym_7877.τ • D.ul v)) :
    (auxDef_653 (D.aux_sym_7877.τ • u)).map p.1.ι = aux_sym_439 (D.aux_sym_283 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439, AuxStruct29.aux_sym_283, huv]

theorem aux_eq_lem_7374 (u : 𝓞 L) :
    aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u))) = ((((D.aux_sym_7877.τ • u : 𝓞 L)) : L), 1) := by
  simp [aux_sym_1536, toF, auxDef_653]

theorem aux_sym_8243 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L)) :
    D.cur.D.aux_sym_10349 (aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u)))) := by
  rw [D.aux_eq_lem_7374 u]
  refine ⟨by simp, fun v' => ?_⟩
  simp only [aux_sym_10033.AuxStruct29.aux_sym_378, D.cur.hg v', toF, auxDef_653]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_one, map_neg, mul_one, one_mul]
  intro h
  apply hu v'
  apply NumberField.RingOfIntegers.ext
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)


theorem dist_nnreal_le_of_number_field_lem_3 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) :
    dist ((w.res p).auxDef_6224 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u))))))
      (D.aux_sym_7877.aux_sym_998.toNNReal • w.auxDef_6224 p x) ≤ g.β / sc.T ^ 9 + g.β / sc.T ^ 100 := by
  rw [D.aux_eq_lem_7374 u]
  have h_step_23817 := D.cur.number_field_log_fld u hu hh V₀ h_step_47763 hpr x hx
  have h_step_47938 := D.cur.mean ((((D.aux_sym_7877.τ • u : 𝓞 L)) : L), 1) (by simp)
  have h_step_17142 : (0 : ℝ) < D.cur.k := by have := D.aux_le_lem_2882; positivity
  have h_step_23599 : D.aux_sym_7877.aux_sym_998.toNNReal • w.auxDef_6224 p x = (w.res p).auxDef_6224 (D.aux_sym_7877.aux_sym_998.toNNReal • x) :=
    ((w.res p).eq_of_nnreal_lem_449 _ _).symm
  rw [h_step_23599]
  refine ((w.res p).dist_le_lem_162 _ _).trans ?_
  set f := D.cur.D.aux_sym_228.aux_sym_347 ((((D.aux_sym_7877.τ • u : 𝓞 L)) : L), 1)
  have hc : dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.aux_sym_2728) ≤ g.β / sc.T ^ 100 := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, AuxNs57.dist_eq_lem_154, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ h_step_17142]
    rw [mul_div_assoc] at h_step_47938
    exact h_step_47938
  calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • f) (((D.cur.k : ℝ≥0))⁻¹ • f.aux_sym_2728) +
        dist (((D.cur.k : ℝ≥0))⁻¹ • f.aux_sym_2728) (D.aux_sym_7877.aux_sym_998.toNNReal • x) := dist_triangle _ _ _
    _ ≤ g.β / sc.T ^ 100 + g.β / sc.T ^ 9 := add_le_add hc h_step_23817
    _ = _ := add_comm _ _

theorem aux_le_lem_2347 (v : C) {d : ℝ} (hd : 0 ≤ d)
    (h : d ^ 2 ≤ 2 * (w.res p).aux_sym_83 D.cur.D.aux_sym_228 (D.aux_sym_283 v) (2 * (D.aux_sym_7877.R₀ + 3)) / D.cur.k) : d ≤ g.β / sc.T ^ 9 := by
  have hT := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_17142 : (0 : ℝ) < D.cur.k := by have := D.aux_le_lem_2882; positivity
  have hOr := D.ord v (2 * (D.aux_sym_7877.R₀ + 3))
  have hβ := g.fld_2271
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  refine h.trans ?_
  rw [div_pow, div_le_div_iff₀ h_step_17142 (by positivity)]
  have hk := D.aux_sym_4204
  have h_step_47911 : 2 * sc.T ^ 58 ≤ sc.T ^ 60 := by
    have : sc.T ^ 60 = sc.T ^ 58 * sc.T ^ 2 := by ring
    rw [this]
    have : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    nlinarith [pow_pos h_step_41466 58]
  have hO : (w.res p).aux_sym_83 D.cur.D.aux_sym_228 (D.aux_sym_283 v) (2 * (D.aux_sym_7877.R₀ + 3)) ≤ g.β ^ 2 * sc.T ^ 40 := hOr
  calc 2 * (w.res p).aux_sym_83 D.cur.D.aux_sym_228 (D.aux_sym_283 v) (2 * (D.aux_sym_7877.R₀ + 3)) * (sc.T ^ 9) ^ 2
      ≤ 2 * (g.β ^ 2 * sc.T ^ 40) * (sc.T ^ 9) ^ 2 := by gcongr
    _ = g.β ^ 2 * (2 * sc.T ^ 58) := by ring
    _ ≤ g.β ^ 2 * sc.T ^ 60 := by gcongr
    _ ≤ g.β ^ 2 * D.cur.k := by gcongr

theorem dist_le_of_number_field_log_lem (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.aux_sym_7877.τ • u) = p.1.ι (D.aux_sym_7877.τ • D.ul v)) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) :
    dist (D.auxDef_261.aux_sym_347 (D.aux_sym_283 v)) (w.auxDef_6224 p x) ≤ D.aux_sym_2174 := by
  have hT := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have hβ := g.fld_2271
  have h_step_5902 : 0 < D.aux_sym_7877.aux_sym_998 := hβ.trans_le D.aux_sym_7877.fld_529
  have hg : (auxDef_653 (D.aux_sym_7877.τ • u)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two]
  have hsq := (w.res p).dist_nnreal_le_of_matrix_lem D.cur.D D.aux_le_lem_2882 (fun v' => (D.cur.hR v').le) hg
    (D.aux_eq_lem_9613 u v huv) (D.aux_sym_8243 u hu) (le_refl (2 * (D.aux_sym_7877.R₀ + 3)))
  have aux_sym_1538 := D.aux_le_lem_2347 v dist_nonneg hsq
  have aux_sym_5488 := D.dist_nnreal_le_of_number_field_lem_3 u hu hh V₀ h_step_47763 hpr x hx
  have aux_sym_2202 : aux_sym_10033.aux_sym_283 (D.aux_sym_283 v) = aux_sym_1536 (aux_sym_439 (D.aux_sym_283 v)) := by simp [AuxStruct29.aux_sym_283, aux_sym_10033.aux_sym_283, aux_sym_1536, aux_sym_439]
  set A₀ : ℝ≥0 := D.aux_sym_7877.aux_sym_998.toNNReal
  have hA₀ : (A₀ : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_5902.le
  have h_step_6426 : A₀ ≠ 0 := by
    intro h; have := congrArg (fun z : ℝ≥0 => (z : ℝ)) h; simp only [hA₀, NNReal.coe_zero] at this; linarith
  set aux_sym_4259 := (w.res p).aux_sym_6016 D.cur.D.aux_sym_228 (aux_sym_1536 (aux_sym_439 (D.aux_sym_283 v)))
  set Af := (w.res p).auxDef_6224 (((D.cur.k : ℝ≥0))⁻¹ • D.cur.D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u)))))
  have e1 : D.auxDef_261.aux_sym_347 (D.aux_sym_283 v) = A₀⁻¹ • (((D.cur.k : ℝ≥0))⁻¹ • aux_sym_4259) := by
    rw [AuxStruct29.auxDef_261, aux_sym_5890.nnreal_eq_lem_74, aux_sym_2202, smul_smul, mul_inv, mul_comm]
  have e2 : w.auxDef_6224 p x = A₀⁻¹ • (A₀ • w.auxDef_6224 p x) := by
    rw [smul_smul, inv_mul_cancel₀ h_step_6426, one_smul]
  rw [e1, e2, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, hA₀]
  have h_step_35581 : dist (((D.cur.k : ℝ≥0))⁻¹ • aux_sym_4259) (A₀ • w.auxDef_6224 p x) ≤
      g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) := by
    calc _ ≤ dist (((D.cur.k : ℝ≥0))⁻¹ • aux_sym_4259) Af + dist Af (A₀ • w.auxDef_6224 p x) := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_comm] at aux_sym_1538; linarith
  have h_step_11398 : g.β / D.aux_sym_7877.aux_sym_998 ≤ 1 := (div_le_one h_step_5902).2 D.aux_sym_7877.fld_529
  have h_step_40367 : 1 / sc.T ^ 100 ≤ 1 / sc.T ^ 9 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_step_256 : (0 : ℝ) ≤ 1 / sc.T ^ 9 := by positivity
  calc D.aux_sym_7877.aux_sym_998⁻¹ * dist (((D.cur.k : ℝ≥0))⁻¹ • aux_sym_4259) (A₀ • w.auxDef_6224 p x)
      ≤ D.aux_sym_7877.aux_sym_998⁻¹ * (g.β / sc.T ^ 9 + (g.β / sc.T ^ 9 + g.β / sc.T ^ 100)) :=
        mul_le_mul_of_nonneg_left h_step_35581 (inv_nonneg.2 h_step_5902.le)
    _ = g.β / D.aux_sym_7877.aux_sym_998 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 100) := by field_simp; ring
    _ ≤ 1 * (2 * (1 / sc.T ^ 9) + 1 / sc.T ^ 9) := by gcongr
    _ ≤ D.aux_sym_2174 := by
      rw [AuxStruct29.aux_sym_2174, show (-9 : ℤ) = -((9 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
      linarith

theorem le_of_number_field_log_lem_3 (u : 𝓞 L) (hu : ∀ v', D.aux_sym_7877.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.aux_sym_7877.τ • u) = p.1.ι (D.aux_sym_7877.τ • D.ul v)) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + u * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.aux_sym_7877.aux_sym_998) :
    t * aux_sym_2804 (w.auxDef_6224 p x) ^ 2 - t * (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ AuxNs4528.aux_sym_281 (D.aux_sym_283 v) (t • w.auxDef_6224 p x) D.auxDef_261 := by
  have hT := sc.aux_sym_5686
  have hβ := g.fld_2271
  have h_step_5902 : 0 < D.aux_sym_7877.aux_sym_998 := hβ.trans_le D.aux_sym_7877.fld_529
  have hg : (auxDef_653 (D.aux_sym_7877.τ • u)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two]
  have hA₀ : ((D.aux_sym_7877.aux_sym_998.toNNReal : ℝ≥0) : ℝ) = D.aux_sym_7877.aux_sym_998 := Real.coe_toNNReal _ h_step_5902.le
  have ht' : t ≤ D.aux_sym_7877.aux_sym_998.toNNReal := by
    rw [← NNReal.coe_le_coe, hA₀]; exact ht
  have h_step_17142 : (0 : ℝ) < D.cur.k := by have := D.aux_le_lem_2882; positivity
  have he := D.dist_nnreal_le_of_number_field_lem_3 u hu hh V₀ h_step_47763 hpr x hx
  have hcon := (w.res p).le_of_matrix_det_lem_8 D.cur.D D.aux_le_lem_2882 (fun v' => (D.cur.hR v').le) D.aux_sym_7877.aux_sym_998.toNNReal hg
    (D.aux_eq_lem_9613 u v huv) (D.aux_sym_8243 u hu) (le_refl (2 * (D.aux_sym_7877.R₀ + 3)))
    (D.ord v (2 * (D.aux_sym_7877.R₀ + 3))) he ht'
  refine le_trans ?_ hcon
  set f := D.cur.D.aux_sym_228.aux_sym_347 (aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u))))
  have aux_sym_706 : aux_sym_1536 (toF (𝔽 := L) (auxDef_653 (D.aux_sym_7877.τ • u))) ≠ 0 := by
    rw [D.aux_eq_lem_7374 u]; simp
  have h_step_24901 : aux_sym_2804 ((w.res p).auxDef_9229 D.cur.D.aux_sym_228) = aux_sym_2804 f := (w.res p).aux_eq_lem_10174 D.cur.D.aux_sym_228 aux_sym_706
  rw [h_step_24901, hA₀]
  have hFa : D.aux_sym_7877.aux_sym_998 * aux_sym_2804 (w.auxDef_6224 p x) - (g.β / sc.T ^ 9 + g.β / sc.T ^ 100) ≤ aux_sym_2804 f / D.cur.k := by
    have h1 := AuxNs57.dist_le_lem_234 (D.aux_sym_7877.aux_sym_998.toNNReal • w.auxDef_6224 p x)
      ((w.res p).auxDef_6224 (((D.cur.k : ℝ≥0))⁻¹ • f))
    rw [aux_sym_10020.aux_eq_lem_14871, hA₀, ((w.res p).aux_eq_lem_3563 _).2, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_inv, NNReal.coe_natCast,
      dist_comm] at h1
    have h2 : (D.cur.k : ℝ)⁻¹ * aux_sym_2804 f = aux_sym_2804 f / D.cur.k := by rw [inv_mul_eq_div]
    linarith
  exact aux_le_lem_3486 t.2 (aux_sym_10020.aux_sym_6881 _) hT hβ D.aux_sym_7877.fld_529 D.aux_sym_4204 rfl rfl hFa

end AuxStruct29

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1601
