module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs15
public import Proofs.Measure.MeasureGaloisNumberFieldLe333
public import Proofs.Measure.MeasureGaloisNumberFieldEq153
public import Proofs.Measure.MeasureGaloisNumberFieldLe385
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Prime.PrimeNnrealLe3
public import Proofs.Ideal.IdealRingHomFinsetLe
public import Proofs.Matrix.MatrixDetIdealLe4
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureGaloisNumberFieldEq135

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3698 {T β a hi aux_sym_10320 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ aux_sym_10320) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (aux_sym_10320 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (aux_sym_10320 + T ^ (-8 : ℤ)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_step_47152
  have h_step_54353 : 0 < X := zpow_pos aux_sym_4786 _
  have h_step_6671 : T ^ (-8 : ℤ) = T * X := by
    rw [h_step_47152, ← zpow_one_add₀ aux_sym_4786.ne']; norm_num
  have h_step_1663 : T ^ 9 * X = 1 := by
    rw [h_step_47152, ← zpow_natCast, ← zpow_add₀ aux_sym_4786.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_step_53037 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt aux_sym_4786.le
    nlinarith
  rw [h_step_6671]
  have h1 : hi * a * aux_sym_10320 ≤ a * (β * T ^ 2) * aux_sym_10320 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_step_53037 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_step_40314 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have aux_sym_5336 : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have aux_sym_5555 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [aux_sym_5555, h_step_1663, mul_one] at aux_sym_5336
    have aux_sym_3657 : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace aux_sym_2505

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : aux_sym_360 L}
  (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C p)

def aux_sym_7097 (aux_sym_10320 : ℝ) : ℝ := D.cur.k * D.aux_sym_7877.aux_sym_998 * (g.β * sc.T ^ 2) * (aux_sym_10320 + sc.T ^ (-8 : ℤ))

theorem aux_le_lem_4526 (w₀ : C) (V₀ : aux_sym_1797 → 𝓞 L) (h_step_47763 : Loc V₀)
    (hpr : aux_sym_297 (fun o => V₀ o ≠ D.aux_sym_7877.V none o + D.ul w₀ * D.aux_sym_7877.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc D.aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (D.aux_sym_7877.U γ)) x) (aux_sym_10320 : ℝ) (hθ₀ : 0 ≤ aux_sym_10320)
    (hθ : aux_sym_6129 (w.auxDef_6224 p x) (D.aux_sym_7528 D.aux_sym_7877.X) ≤ aux_sym_10320) (q : ℕ) (hq : 2 * auxDef_5197 sc g ≤ q) :
    (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ D.aux_sym_7097 aux_sym_10320 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_45916 : 0 < g.β := g.fld_2271
  have h_step_5902 : g.β ≤ D.aux_sym_7877.aux_sym_998 := D.aux_sym_7877.fld_529
  have h_step_47831 : 0 < D.aux_sym_7877.aux_sym_998 := lt_of_lt_of_le h_step_45916 h_step_5902
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.aux_sym_7415.1.2.2.2.1
  have h_step_4282 : 1 ≤ D.hi := le_trans h_step_10953 (le_trans D.aux_sym_4805 D.lo_le)
  have h_step_5248 : 0 ≤ D.hi := by linarith
  obtain ⟨h_step_45997, -, -⟩ := aux_sym_3104.1 D.aux_sym_7877.aux_sym_4795
  have h_step_22763 : Loc D.aux_sym_7877.X := h_step_45997.1
  have hoff : ∀ v, D.aux_sym_7877.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.fld_2414 v).2
    omega
  have h_step_6378 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (aux_sym_8728 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.card_eq_lem_11, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.aux_sym_7877.log_card_fld_4.2])
  have h_step_34051 : aux_sym_297 (fun o => (fun v => aux_sym_1850 (w.aux_decl_33 1) v) (D.aux_sym_7877.X o) ≠
      D.aux_sym_7877.V none o + (0 : 𝓞 L) * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => aux_sym_1850 (w.aux_decl_33 1) v) (D.aux_sym_7877.X o) ≠
        D.aux_sym_7877.V none o + (0 : 𝓞 L) * D.aux_sym_7877.V (some (.inr D.aux_sym_7877.j)) o) = fun _ => False := by
      funext o; simp [AuxNs4655.V]
    rw [this, aux_sym_4249.aux_sym_1256.AuxNs325.aux_eq_zero_lem_490 (fun _ h => h)]
    positivity
  obtain ⟨y, hy, h_step_33282, hyc⟩ := D.cur.number_field_log_fld_2 0 hoff h_step_6378 D.hi h_step_4282 D.aux_sym_6003 (aux_sym_8728 w.D N) hcard D.aux_sym_7877.X h_step_45997
    (fun v => aux_sym_1850 (w.aux_decl_33 1) v) h_step_34051 ∅ (by simp) (by simp)
  have aux_sym_3898 : D.aux_sym_7877.D₁ ≤ D.aux_sym_7877.aux_decl_973 D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), τ')) := by
      refine mul_nonneg h_step_5248 (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) * min D.hi μ / μ) =
        D.aux_sym_7877.D₁ := by
      unfold AuxNs4655.D₁ integralNnrealFinsetDef_2
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.aux_sym_7877.a (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ = 0
      · have : (D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ = 0 := by
          simp only [AuxNs4655.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.aux_sym_3054 m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold AuxNs4655.aux_decl_973
    rw [heq]
    simp
    linarith
  have hg0 : (auxDef_653 (0 : 𝓞 L)).det = 1 := by simp [auxDef_653, Matrix.det_fin_two]
  have h_step_46133 : (auxDef_653 (0 : 𝓞 L)).map p.1.ι = aux_sym_439 (((0 : aux_sym_7243 p.1.P)) : OnePoint (aux_sym_7243 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [auxDef_653, aux_sym_439]
  have hcon := (w.res p).le_of_matrix_det_lem_48 D.cur.D.aux_sym_228 hg0 h_step_46133 hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.aux_sym_7877.aux_sym_998.toNNReal with h_step_6211
  have ha0 : a ≠ 0 := by
    rw [h_step_6211]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 h_step_47831).ne'
  have h_step_19706 : (a : ℝ) = D.cur.k * D.aux_sym_7877.aux_sym_998 := by
    rw [h_step_6211, NNReal.coe_mul, Real.coe_toNNReal _ h_step_47831.le]; simp
  set s : OnePoint (aux_sym_7243 p.1.P) := D.aux_sym_283 w₀ with h_step_18713
  have h_step_23817 : ((w.res p).auxDef_9229 D.cur.D.aux_sym_228).aux_sym_347 s = a • D.auxDef_261.aux_sym_347 s := by
    rw [aux_sym_2505.auxDef_261, (w.res p).nnreal_eq_lem_74, ← h_step_6211, smul_inv_smul₀ ha0, (w.res p).aux_eq_lem_6971]
  have h_step_42453 := D.dist_le_of_number_field_log_lem (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ h_step_47763 hpr x hx
  case hh =>
    have h1 := D.aux_sym_7599 w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h_step_34886 : 1 ≤ sc.T ^ 62 := one_le_pow₀ aux_sym_9572
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos aux_sym_4786]
      _ ≤ sc.T ^ 2 := by nlinarith
  set aux_sym_7528 : (w.A.res p.1.P).M.F := D.aux_sym_7528 D.aux_sym_7877.X with h_step_9688
  have h_step_37984 : H D.aux_sym_7877.X ≤ sc.T := by
    rw [h_step_45997.H, w.card_eq_lem_11, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.aux_sym_7877.log_card_fld_4.2]
  have h_step_44191 : aux_sym_2804 aux_sym_7528 ≤ √sc.T := by
    have h2 : aux_sym_2804 aux_sym_7528 ^ 2 = H D.aux_sym_7877.X := aux_eq_lem_12804 h_step_22763
    rw [← Real.sqrt_sq (aux_sym_10020.aux_sym_6881 aux_sym_7528)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact h_step_37984)
  have h_step_23599 : D.hi.toNNReal • aux_sym_7528 = (w.res p).auxDef_6224 (D.hi.toNNReal • aux_sym_9505 w.W D.aux_sym_7877.X) := by
    rw [(w.res p).eq_of_nnreal_lem_449]
    have := aux_eq_lem_6944 w.toAuxStruct6 p h_step_22763
    simp only [AuxStruct6.auxDef_6224] at this
    rw [this]
  have hdy : dist ((w.res p).auxDef_6224 y) (D.hi.toNNReal • aux_sym_7528) ≤ 3 := by
    rw [h_step_23599]; exact le_trans ((w.res p).dist_le_lem_162 _ _) h_step_33282
  set h_step_44968 := D.auxDef_261.aux_sym_347 s with h_step_27256
  have h_step_20274 : aux_sym_6129 h_step_44968 aux_sym_7528 ≤ aux_sym_10320 + √sc.T * D.aux_sym_2174 := by
    have e1 := aux_sym_10020.dist_le_lem_5 aux_sym_7528 h_step_44968 (w.auxDef_6224 p x)
    have e2 : aux_sym_2804 aux_sym_7528 * dist h_step_44968 (w.auxDef_6224 p x) ≤ √sc.T * D.aux_sym_2174 :=
      mul_le_mul h_step_44191 h_step_42453 dist_nonneg (Real.sqrt_nonneg _)
    rw [aux_sym_10020.aux_sym_876 h_step_44968 aux_sym_7528]
    rw [aux_sym_10020.aux_sym_876] at hθ
    linarith
  set hh := (w.res p).auxDef_9229 D.cur.D.aux_sym_228 with h_step_28323
  have hw : aux_sym_6129 (hh.aux_sym_347 s) ((w.res p).auxDef_6224 y) ≤
      D.hi * (a * (aux_sym_10320 + √sc.T * D.aux_sym_2174)) + 3 * aux_sym_2804 hh := by
    have e1 := aux_sym_10020.dist_le_lem_5 (hh.aux_sym_347 s) ((w.res p).auxDef_6224 y) (D.hi.toNNReal • aux_sym_7528)
    have e2 : aux_sym_2804 (hh.aux_sym_347 s) * dist ((w.res p).auxDef_6224 y) (D.hi.toNNReal • aux_sym_7528) ≤ aux_sym_2804 hh * 3 := by
      rw [aux_sym_10033.AuxNs4528.aux_eq_lem_8989]; exact mul_le_mul_of_nonneg_left hdy (aux_sym_10020.aux_sym_6881 _)
    have aux_sym_7858 : aux_sym_6129 (hh.aux_sym_347 s) (D.hi.toNNReal • aux_sym_7528) = D.hi * (a * aux_sym_6129 h_step_44968 aux_sym_7528) := by
      rw [aux_sym_10020.eq_of_nnreal_lem_359, h_step_23817, aux_sym_10020.aux_sym_1725, Real.coe_toNNReal _ h_step_5248]
    have aux_sym_755 : D.hi * (a * aux_sym_6129 h_step_44968 aux_sym_7528) ≤ D.hi * (a * (aux_sym_10320 + √sc.T * D.aux_sym_2174)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_20274 a.2) h_step_5248
    linarith
  have h0 : D.cur.D.aux_sym_228.aux_sym_92 - 3 * D.cur.err ≤
      AuxNs4528.aux_sym_281 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) ((1 : ℝ≥0) • (w.res p).auxDef_6224 y) hh +
        (w.res p).aux_sym_83 D.cur.D.aux_sym_228 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) q := by
    rw [one_smul]
    have aux_sym_4448 := D.cur.aux_sym_4155
    have aux_sym_6142 : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left aux_sym_3898 aux_sym_6142
    linarith
  have aux_sym_8036 : ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have aux_sym_4448 : hh.aux_sym_92 + ((w.res p).aux_sym_83 D.cur.D.aux_sym_228 ((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)) q +
      (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q) ≤ D.cur.D.aux_sym_228.aux_sym_92 + 3 * D.cur.err := by
    have hb := (w.res p).sum_le_of_finset_lem_65 D.cur.D.aux_sym_228 {((0 : aux_sym_7243 p.1.P) : OnePoint (aux_sym_7243 p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair aux_sym_8036] at hb
    linarith [D.cur.aux_sym_4207]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have h_step_7688 := aux_sym_9833.Field.AuxNs6869.le_of_nnreal_lem_11 (K := aux_sym_7243 p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).aux_le_lem_3709 _).1
    h0 hw aux_sym_4448 le_rfl
  have hH : 3 * aux_sym_2804 hh ≤ D.cur.err := by
    rw [h_step_28323, (w.res p).aux_eq_lem_10174 D.cur.D.aux_sym_228 (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.aux_sym_7458
  have hfin := aux_le_lem_3698 hT h_step_45916 (a := D.cur.k * D.aux_sym_7877.aux_sym_998) (mul_le_mul hk h_step_5902 h_step_45916.le (Nat.cast_nonneg _))
    D.aux_sym_6003 hθ₀ D.cur.aux_sym_4207 D.cur.aux_sym_6813 hH
  rw [h_step_19706] at h_step_7688
  simp only [aux_sym_2505.aux_sym_2174, NNReal.coe_one, one_mul] at h_step_7688
  unfold aux_sym_2505.aux_sym_7097
  linarith [h_step_7688, hfin]

theorem le_of_nnreal_lem_135 {aux_sym_7097 : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ aux_sym_7097)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.sumDef_92 - D.o - aux_sym_7097 / (D.cur.k * D.aux_sym_7877.aux_sym_998) ≤ AuxNs4528.aux_sym_281 OnePoint.infty (t • D.aux_sym_7528 D.Y) D.auxDef_261 :=
  aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1984.le_of_nnreal_lem_137 D hOr t ht

theorem dist_le_lem_318 {aux_sym_7097 : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ aux_sym_7097) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ))
      D.aux_sym_7877.V x) :
    dist (D.auxDef_261.aux_sym_347 OnePoint.infty) (w.auxDef_6224 p x) ≤ D.aux_sym_2174 + √(2 * aux_sym_7097 / D.cur.k) / D.aux_sym_7877.aux_sym_998 :=
  aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1797.dist_le_lem_279 D hOr x hx

theorem le_of_nnreal_lem_32 {aux_sym_7097 : ℝ}
    (hOr : ∀ q, 2 * auxDef_5197 sc g ≤ q → (w.res p).aux_sym_83 D.cur.D.aux_sym_228 OnePoint.infty q ≤ aux_sym_7097) (x : w.W.M.F)
    (hx : w.AuxNs6522 sc (D.aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.aux_sym_7877.τ) (some (.inr ()), D.aux_sym_7877.τ))
      D.aux_sym_7877.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.aux_sym_7877.aux_sym_998) :
    t * aux_sym_2804 (w.auxDef_6224 p x) ^ 2 - t * (aux_sym_2804 (w.auxDef_6224 p x) + 1) * sc.T ^ (-8 : ℤ) - t * aux_sym_7097 / (D.cur.k * D.aux_sym_7877.aux_sym_998 ^ 2) ≤
      AuxNs4528.aux_sym_281 OnePoint.infty (t • w.auxDef_6224 p x) D.auxDef_261 :=
  aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2596.le_of_nnreal_lem_162 D hOr x hx t ht

end aux_sym_2505

end aux_sym_9833.Field.AuxNs305.AuxNs6869
