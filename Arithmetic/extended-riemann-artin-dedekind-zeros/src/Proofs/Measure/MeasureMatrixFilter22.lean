module

public import Proofs.Measure.MeasureZmodFilter11
import Proofs.Measure.MeasureDistNnreal16
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureDistNnreal19
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Metric.DistLogNnrealLe16
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasureTendstoNhdsLe7
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_142.MeasureMatrixNs28

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_lem_22791 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : aux_sym_740 x R) : x.AuxNs381 R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem aux_lem_20485 {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} {R : ℝ} (h : x.AuxNs381 R) : aux_sym_740 x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem aux_lem_27151 {z : w.A.M.F} {R R' : ℕ} (h : aux_sym_10033.AuxNs2652 z R) (hR : R ≤ R') :
    aux_sym_10033.AuxNs2652 z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem of_nnreal_lem_323 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).AuxNs381 (R : ℝ≥0) := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
    apply aux_sym_6440.ext
    funext a
    rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
    split_ifs with c1 c2
    · symm
      apply top_unique
      rw [← h1]
      apply u.anti
      push_cast at c1
      rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
      linarith
    · rfl
    · symm
      apply h2
      push_cast at c2
      exact div_lt_div_of_pos_right (by linarith) aux_sym_9449
  have := aux_sym_6440.of_nnreal_lem_371 (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem aux_le_lem_8500 (a : ℤ) : aux_sym_109 (aux_sym_439 a) ≤ 1 + a.natAbs := by
  unfold aux_sym_109
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [aux_sym_439]

private theorem log_sum_lem_2 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) N) (hf : ∀ v, w.A.AuxNs1526 (y v)) :
    w.A.AuxNs1526 ((auxDef_7061 hν y N hy).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((auxDef_7061 hν y N hy).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 aux_sym_2202.1
  have h_step_15810 : ∀ v, aux_sym_439 (ν v) 0 0 * pt.1 + aux_sym_439 (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := aux_sym_2202.2 v
    simp only [aux_sym_439, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : aux_sym_279.AuxNs3693 w.A k := aux_sym_9833.matrixDetDef_37 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) y N hy hf (Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)))
    (fun v => Finset.le_sup (f := fun v => aux_sym_109 (aux_sym_439 (ν v))) (Finset.mem_univ v))
  have hoff : E.aux_sym_10349 (aux_sym_154 pt) := aux_sym_9833.of_matrix_det_lem_11 (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) hp h_step_15810 y N hy
  have hE : auxDef_7061 hν y N hy = E.toAuxStruct29 := rfl
  have h_step_10213 : (E.aux_sym_5734 : ℝ) = k * N :=
    aux_sym_9833.eq_of_matrix_det_lem_13 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) y N hy
  have key := w.aux_sym_8186.fld_2069 E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = aux_sym_154 pt := rfl
  rw [hE, hq, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E.toAuxStruct29 hoff]
  refine ⟨aux_sym_279.aux_lem_29929 E.toAuxStruct29 hf (aux_sym_154 pt), ?_⟩
  rw [h_step_10213] at key
  exact key

private theorem aux_lem_30409 {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (h_step_28515 : dist r z ≤ e) (hu : aux_sym_740 u (R / t)) (h_step_43379 : dist u z ≤ o) :
    ∃ y, w.A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (aux_sym_10033.aux_decl_664 R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hs := aux_sym_9833.IsRat.aux_sym_7795 hr t
  have hc := IsRat.aux_decl_133 w.aux_sym_8186 hs (R : ℝ≥0)
  set c := (t • r).aux_decl_133 (R : ℝ≥0) with h_step_47321
  set m := |c.aux_sym_181| with h_step_20199
  have hcR : aux_sym_740 c R := by simpa using aux_lem_20485 (aux_sym_6440.of_nnreal_lem_371 (t • r) (R : ℝ≥0))
  have h_step_53201 : m ≤ R := (aux_sym_740.aux_sym_9458 hcR hm).2
  have hW : c.aux_sym_2728.AuxNs381 ((R : ℝ≥0) + m) := aux_lem_22791 hc.range
  obtain ⟨y, hfy, h_step_18595, h_step_12033, hdy⟩ := aux_sym_4249.AuxNs1028.AuxNs5013.dist_le_of_nnreal_lem_53 w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left h_step_28515 t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left h_step_43379 t.2
  have a1 : dist (aux_sym_10033.aux_decl_664 R (t • z)) ((t • z).aux_decl_133 (R : ℝ≥0)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • z).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).aux_decl_133 (R : ℝ≥0)) c ≤ t * e := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have aux_sym_6778 : (t • r).aux_sym_181 = 0 := hs.mean
  have a3 : dist c c.aux_sym_2728 ≤ 2 * (t * e + t * o) := by
    rw [aux_sym_4249.AuxNs1028.AuxNs2793.dist_eq_lem_154 hm]
    have h1 := aux_sym_6440.dist_le_lem_339 hm c (t • r)
    rw [aux_sym_6778, sub_zero] at h1
    have h2 := aux_sym_6440.dist_le_of_nnreal_lem_60 (x := t • r) (of_nnreal_lem_323 ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have aux_sym_6438 : dist c.aux_sym_2728 y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, aux_lem_27151 h_step_18595 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.aux_sym_2728 := h_step_12033
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (aux_sym_10033.aux_decl_664 R (t • z)) ((t • z).aux_decl_133 (R : ℝ≥0)) c y
    have := dist_triangle c c.aux_sym_2728 y
    linarith

private theorem aux_le_lem_6167 {k t G a N Hn h S D : ℝ} (aux_sym_6640 : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (aux_sym_799 : 1 ≤ t) (aux_sym_6804 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (h_step_4532 : 0 ≤ Hn) (h_step_38948 : Hn ≤ 2 * G)
    (aux_sym_8602 : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_6142 : 0 ≤ k := by linarith
  have h_step_13465 : 1 ≤ k * t := by nlinarith
  have h_step_24571 : 0 < k * t := by linarith
  have h_step_515 : k ≤ G := hka.trans haG
  have h_step_41708 : h ≤ G := hh.trans haG
  have h_step_848 : 0 ≤ k * N := mul_nonneg aux_sym_6142 aux_sym_6804
  have h_step_47642 : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul h_step_515 hN aux_sym_6804 h_step_41509
      _ = 3 * G ^ 5 := by ring
  have h_step_16534 : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ h_step_848 h_step_47642 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul h_step_16534 h_step_41708 aux_sym_8602 (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) h_step_47642 h_step_848 (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have h_step_3348 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_37597 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ aux_sym_4939 (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_step_23152 : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have h_step_42554 : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ aux_sym_4939 (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h_step_42554 (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with h_step_45036
  have hP0 : 0 ≤ P := by positivity
  have h_step_39703 : P ≤ 216009 * G ^ 16 := by linarith
  have h_step_19628 : D ≤ k * t * G ^ 20 + P := by linarith
  have h_step_13890 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ h_step_24571]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left h_step_19628 (inv_nonneg.2 h_step_24571.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem of_nnreal_lem_296 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_step_33949 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (aux_sym_2202 : auxDef_4804 ν pt) (aux_sym_2965 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_step_25335 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_step_50127 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → AuxStruct302 w Γ) {o : ℝ} (ho : ∀ v, AuxNs5581 (z v) (R / t) o)
    (hz : ∀ v, AuxNs207.AuxNs243 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    AuxNs207.AuxNs243 (AuxStruct302.smul 3 (aux_sym_5632 hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  obtain ⟨aux_sym_8951, -, -⟩ := aux_sym_9897
  have aux_sym_9572 : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) aux_sym_8951
  clear aux_sym_8951
  have aux_sym_6142 : 0 < k := by omega
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
  have h_step_41314 : (0 : ℝ) < (t : ℝ) := by linarith
  have aux_sym_9449 : (0 : ℝ≥0) < t := by exact_mod_cast h_step_41314
  choose r hr h_step_28515 using fun v => hz v X hX
  choose u hu h_step_43379 using fun v => ho v X hX
  have h_step_6475 : 0 ≤ o := le_trans dist_nonneg (h_step_43379 ⟨0, aux_sym_6142⟩)
  choose y hfy h_step_18595 h_step_12033 hdy using fun v => aux_lem_30409 aux_sym_9449 (hr v) (h_step_28515 v) (hu v) (h_step_43379 v)
  obtain ⟨aux_sym_7634, h_step_10328⟩ := log_sum_lem_2 hν aux_sym_2202 y (2 * R + 1) h_step_18595 hfy
  have aux_sym_2439 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := aux_sym_2202
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = auxDef_7061 hν y (2 * R + 1) h_step_18595 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = nnrealDef_29 hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at aux_sym_7634 h_step_10328
  have h_step_23094 : aux_sym_10033.AuxNs2652 (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) D'.aux_sym_5734 := aux_sym_10033.AuxStruct29.aux_lem_3719 D' aux_sym_2439
  have h_step_10213 : (D'.aux_sym_5734 : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact aux_sym_9833.eq_of_matrix_det_lem_13 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) y _ h_step_18595
  have aux_sym_2568 := IsRat.aux_sym_2728 w.aux_sym_8186 aux_sym_7634 (aux_sym_9833.aux_lem_5951 h_step_23094)
  have aux_sym_4641 := aux_sym_9833.IsRat.aux_sym_7795 aux_sym_2568 (((k : ℝ≥0) * t)⁻¹)
  have aux_sym_9959 := aux_sym_9833.IsRat.aux_sym_7795 aux_sym_4641 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have h_step_24571 : (0 : ℝ) < k * t := mul_pos h_step_53081 h_step_41314
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, aux_sym_9959.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have h_step_47938 : |(D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_181| ≤ D'.aux_sym_5734 :=
      (aux_sym_740.aux_sym_9458 (aux_sym_9833.aux_lem_5951 h_step_23094) hm).2
    have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.aux_sym_5734 : ℝ) + |(D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_181|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 h_step_24571.le)
          rw [h_step_10213] at h_step_47938 ⊢
          push_cast at h_step_47938 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ h_step_41314]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have h_step_22780 : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, aux_sym_6589⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, aux_sym_6142⟩, Finset.mem_univ _⟩ fun v => aux_sym_109 (aux_sym_439 (ν v))
      rw [aux_sym_6589]
      have h1 : ((aux_sym_109 (aux_sym_439 (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast aux_le_lem_8500 (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := aux_sym_2965.1 v
      linarith
    have h_step_40671 : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have h_step_43527 : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le aux_sym_2965.2.1 aux_sym_2965.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_step_12033 v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have aux_sym_5417 : Real.log (2 * ((Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have aux_sym_8433 : w.d.D (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => aux_sym_109 (aux_sym_439 (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine h_step_10328.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact aux_le_lem_6167 (by exact_mod_cast (by omega : 1 ≤ k)) h_step_33949 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup h_step_40671 h_step_43527 hS aux_sym_8433
  · have hY : (AuxStruct302.smul 3 (aux_sym_5632 hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have h_step_41584 : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have h_step_11302 : ∀ v, D.z v = aux_sym_10033.aux_decl_664 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 D' D hgg _ aux_sym_2439
    have aux_sym_5488 : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [h_step_41584, h_step_11302, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_step_56180 := aux_sym_6440.dist_le_lem_184 hm (D'.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 htT
    have aux_sym_7858 : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (h_step_56180.trans (aux_sym_1538.trans aux_sym_5488)) (inv_nonneg.2 h_step_24571.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) aux_sym_4786.le
          linarith


end aux_sym_10207.aux_sym_142.MeasureMatrixNs28
