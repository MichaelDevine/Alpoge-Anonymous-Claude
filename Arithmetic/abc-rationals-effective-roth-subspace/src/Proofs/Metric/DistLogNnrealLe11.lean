import Proofs.Finset.NnrealFinsetCardLe15
import Proofs.Finset.NnrealFinsetCardLe17
import Proofs.Metric.DistExpNnreal
import Proofs.General.AuxLemmas1317

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem dist_nnreal_le_lem_17 (q : Nat.Primes) (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).dist_nnreal_eq_zero_lem _ _).1.trans ?_
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.pl q).aux_sym_1852 y y') (Nat.cast_nonneg m)

private theorem dist_nnreal_le_lem_21 (q : Nat.Primes) (g : aux_sym_4202) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) ((A.pl q).aux_sym_344 ((m : ℝ≥0) • y)) ≤
      m * dist (g • y) y := by
  rw [← (A.aux_eq_lem_8588 q g _ y ((A.pl q).aux_sym_344 y)).1, A.toAuxStruct53.eq_of_nnreal_lem_290]
  exact dist_nnreal_le_lem_17 q m (g • y) y

private theorem log_le_lem_302 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have aux_sym_5417 : Real.log (2 * R) ≤ 2 * R :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := by gcongr
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_le_lem_5609 (h : K.AuxNs6394) : 1 + 1 ≤ K.Q ^ 59 := by
  have := h.aux_le_lem_8804 (i := 0) (j := 59) (by norm_num)
  rw [pow_zero] at this
  omega

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem aux_lem_3838 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    R.auxDef_6778 q m := by
  have hloc : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have aux_sym_9871 := (K.of_card_lem_104 h (Z' := R.Z) 1 R.aux_sym_662 (fun α => (aux_le_lem_213 h α).2)
    (card_le_lem_233 h hs).1).2.1
  have hc := aux_le_lem_5609 h
  have hy := (AuxNs3387.AuxNs6121.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 R.fld_1797 R.aux_sym_4476.2 (by norm_num) (by norm_num)
    hc).1
  have hd : dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • R.yp)) (R.aux_decl_422 q m) ≤
      m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482 + (K.auxDef_10380 60 + K.auxDef_10380 60 + 1)) := by
    refine (dist_nnreal_le_lem_17 q m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [dist_comm]
    linarith [(abs_le.1 hy).2, aux_le_lem_2548 h hs]
  have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
    rw [h.aux_eq_lem_14878 K.π (a := 15) (i := 5) (j := 20) rfl]
    have := h.aux_le_lem_5181 (i := 0) (j := 5) (by norm_num)
    rw [pow_zero] at this
    exact div_le_div_of_nonneg_left h.aux_sym_10912.1.le (by norm_num) (by linarith)
  have e1 : (K.Q : ℝ) ^ 15 * (m * K.auxDef_10380 59) = m * K.auxDef_10380 44 := by
    rw [mul_left_comm, h.aux_eq_lem_4604 (a := 15) (i := 44) rfl]
  have h_step_21208 := h.aux_le_lem_5181 (i := 0) (j := 2) (by norm_num)
  have h_step_20334 := h.aux_le_lem_2386 (i := 0) (j := 44) (by norm_num)
  have h_step_14821 := h.aux_le_lem_2386 (i := 0) (j := 60) (by norm_num)
  rw [K.aux_eq_lem_5984] at h_step_20334 h_step_14821
  have hunit : K.auxDef_10380 44 +
      2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.auxDef_482 + (K.auxDef_10380 60 + K.auxDef_10380 60 + 1)) ≤
      2 * (K.Q : ℝ) ^ 2 * K.auxDef_482 := by
    nlinarith [h.aux_le_lem_4513]
  refine ((aux_lem_21611 h hs hloc (div_nonneg h.aux_sym_10912.1.le (h.aux_lt_lem_170 20).le)
    (mul_nonneg hm (h.aux_lt_lem_1327 59).le) hg.step).aux_sym_4025 (R.aux_decl_422 q m)).mono hp ?_
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left hunit hm]

theorem dist_le_lem_322 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (hg : AuxNs2605 R q m) (g : aux_sym_4202) (hoff : auxDef_8549 (auxDef_14037 g (R.Z ∘ Sum.inl)) (R.Z ∘
        Sum.inl) K.π) :
    dist (g • R.aux_decl_422 q m) (R.aux_decl_422 q m) ≤ m * (3 * K.auxDef_10380 60) := by
  have h_step_36678 : measureDef_6 (R.Z ∘ Sum.inl) (auxDef_10393 K dep ∘ Sum.inl) 0 :=
    aux_lem_26229.1 R.Z (auxDef_10393 K dep) 0 R.aux_sym_662 ⟨Sum.inl, Sum.inl_injective⟩
  have aux_sym_9871 := (K.of_card_lem_104 h (Z' := R.Z ∘ Sum.inl) 1 h_step_36678 (fun α => (aux_le_lem_213 h _).2)
    (card_le_lem_233 h hs).2.1).2.1
  have hc := aux_le_lem_5609 h
  have h_step_27897 := (R.aux_sym_4390.smul h g fun α => R.aux_sym_662.1 (Sum.inl α)).aux_lem_20695 h (i := 99) hoff
  have hy := (AuxNs3387.AuxNs6121.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 h_step_27897 R.aux_sym_4390 (by norm_num) (by norm_num) hc)
  have : dist (g • R.y₀) R.y₀ ≤ 3 * K.auxDef_10380 60 := by
    linarith [(abs_le.1 hy.1).2, hy.2.2.2.2, h.aux_le_lem_8925 (i := 60) le_rfl]
  exact (dist_nnreal_le_lem_21 q g m R.y₀).trans (mul_le_mul_of_nonneg_left this m.cast_nonneg)

theorem aux_lem_22723 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    distLogDef_7 K q (R.aux_decl_422 q m) := by
  have aux_sym_9871 := (K.of_card_lem_104 h (Z' := R.Z) 1 R.aux_sym_662 (fun α => (aux_le_lem_213 h α).2)
    (card_le_lem_233 h hs).1).2.1
  have hc := aux_le_lem_5609 h
  have hy := (AuxNs3387.AuxNs6121.dist_eq_zero_of_nnreal_lem_4 h aux_sym_9871 R.fld_1797 R.fld_1797 (by norm_num) (by norm_num)
    hc).2.2.1
  have hN : 0 ≤ aux_sym_2804 R.y₀.aux_sym_2728 := by
    rw [← aux_sym_9762.dist_eq_lem_21 (A.pl q)]
    exact dist_nonneg
  have hlu : m * Real.log (q : ℕ) ≤ K.auxDef_12364 := by linarith [hg.hi, h.aux_sym_2227.1]
  have h_step_8553 : K.auxDef_10380 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 / 2 * K.J := by
    have h1 := h.aux_le_lem_2386 (i := 0) (j := 73) (by norm_num)
    have h2 := h.aux_le_lem_5181 (i := 0) (j := 8) (by norm_num)
    rw [K.aux_eq_lem_5984, pow_zero] at *
    exact mul_le_mul_of_nonneg_right (by nlinarith [h.aux_lt_lem_508]) h.aux_lt_lem_956.le
  unfold distLogDef_7 aux_sym_4113.aux_decl_422
  rw [aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, NNReal.coe_natCast]
  calc Real.log (q : ℕ) * (m * aux_sym_2804 R.y₀.aux_sym_2728) = (m * Real.log (q : ℕ)) * aux_sym_2804 R.y₀.aux_sym_2728 := by ring
    _ ≤ K.auxDef_12364 * (AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) 0 + K.auxDef_10380                                60) :=
        by
        gcongr
        · exact h.aux_lt_lem_59.le
        · linarith [(abs_le.1 hy).2]
    _ = K.auxDef_12364 * AuxNs6801.nnrealDef_119 K.level (nnrealDef_115 K dep τ) 0 + K.auxDef_10380                                 73 *
        K.J := by
        rw [mul_add, K.aux_eq_lem_12789]
    _ ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J := by
        linarith [aux_le_lem_4388 h hs]

theorem AuxNs336 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    AuxNs114.AuxNs1676 K.level R.I (fun y => -AuxNs4466.logDef_98 d q (R.aux_decl_422 q m) y)
      ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J) (K.auxDef_10380 60 * K.J) (K.J / (K.Q : ℝ) ^ 60) := by
  have hvol : (A.pl q).aux_sym_10069 (R.aux_decl_422 q m) = 0 := ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1
  refine ⟨fun y z hy hz => ?_, fun g y hg' hy => ?_, fun y hy => ?_⟩
  · have := (AuxNs4466.aux_lem_27171.aux_sym_5842 A d q (R.aux_decl_422 q m) hvol).2 K.level.aux_sym_9884 y z
      K.level.aux_sym_1745 K.level.aux_sym_9712.box
      K.level.fld_1139 hy.1 hz.1 hy.2.1 hz.2.1
    have := log_le_lem_302 K.level.aux_sym_9712.nonneg K.level.fld_1139
    linarith [h.aux_sym_2476]
  · obtain ⟨I', hdisj, h_step_55918⟩ := hg'
    have h_step_1592 : auxDef_8549 (auxDef_14037 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [show auxDef_14037 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl from
        funext fun x => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj.symm (R.fld_878 x)]
      exact (show auxDef_8549 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 by simp [auxDef_8549, aux_sym_1256.aux_sym_297]).trans
        h.aux_sym_10912.1.le
    have hd := hg.dist_le_lem_322 h hs g h_step_1592
    have e1 := (AuxNs4466.aux_lem_27171.aux_sym_1397 A d q g (g⁻¹ • R.aux_decl_422 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (AuxNs4466.aux_lem_27171.lipschitz A d q (g⁻¹ • R.aux_decl_422 q m) (R.aux_decl_422 q m)
      ((A.aux_eq_lem_12039 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.aux_decl_422 q m) (R.aux_decl_422 q m) =
        dist (g • R.aux_decl_422 q m) (R.aux_decl_422 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have hn : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
    have aux_sym_1236 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have := h.aux_le_lem_5181 (i := 0) (j := 13) (by norm_num)
      have := h.aux_eq_lem_8302
      nlinarith [hg.hi, h.aux_sym_2227.1, h.aux_lt_lem_59]
    have aux_sym_5024 : Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g⁻¹ • R.aux_decl_422 q m) (R.aux_decl_422 q m))
        ≤ K.auxDef_10380 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_decl_422 q m) (R.aux_decl_422 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * (m * (3 * K.auxDef_10380 60))) := by gcongr
        _ = K.auxDef_10380 60 * aux_sym_2804 y.aux_sym_2728 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.auxDef_10380 60 * aux_sym_2804 y.aux_sym_2728 * K.J := by
          gcongr
          exact mul_nonneg (h.aux_lt_lem_1327 60).le hn
        _ = K.auxDef_10380 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by ring
    change -AuxNs4466.logDef_98 d q (R.aux_decl_422 q m) y - K.auxDef_10380 60 * K.J * aux_sym_2804 y.aux_sym_2728 ≤
      -AuxNs4466.logDef_98 d q (R.aux_decl_422 q m) (A.toAuxStruct53.aux_sym_192 g y)
    rw [e1]
    linarith [(abs_le.1 e2).2]
  · calc -AuxNs4466.logDef_98 d q (R.aux_decl_422 q m) y
        ≤ Real.log ((q : ℕ) : ℝ) * dist (R.aux_decl_422 q m) AuxNs423.o * aux_sym_2804 y.aux_sym_2728 :=
          (AuxNs4466.aux_lem_27171.lipschitz A d q _ _ hvol hvol).2.2.2.1 y hy.1
      _ ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J * aux_sym_2804 y.aux_sym_2728 :=
          mul_le_mul_of_nonneg_right (hg.aux_lem_22723 h hs) dist_nonneg

end AuxNs2605

end aux_sym_4781.AuxStruct286
