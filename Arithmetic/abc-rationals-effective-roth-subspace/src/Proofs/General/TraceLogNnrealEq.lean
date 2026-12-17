import Proofs.Finset.TraceLogEnnrealLe
import Proofs.ZMod.ZmodCoprimeNnreal2
import Proofs.Metric.DistLogNnrealEq4
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasurableMeasureIntegrable2
import Proofs.Measure.MeasureMatrixEventuallyMem
import Proofs.Measure.MeasureMatrixFilterDefs3
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegralDefs
import Proofs.Measure.MeasurableMeasureIntegrableEq13

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_eq_lem_13833 {F' : Type} [Field F'] (B : AuxStruct53 F') (g : aux_sym_4202)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.aux_sym_192 g (aux_sym_6440.aux_sym_294 S) = aux_sym_6440.aux_sym_294 S := by
  refine aux_sym_6440.ext (funext fun c => ?_)
  rw [AuxStruct53.aux_sym_4406, aux_sym_6440.aux_sym_4019]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem aux_le_lem_7370 {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem aux_eq_lem_5768 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) :
    u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433,
    aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem nnreal_le_lem_67 {A : aux_sym_279} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    aux_sym_2804 (y ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 + k := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have h₁ : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ≤ 1 := by
    have h₂ := (aux_sym_6440.aux_sym_630 T).trans_eq hm
    rw [← aux_sym_6440.aux_eq_lem_10643] at h₂
    nlinarith [aux_sym_6881 (aux_sym_6440.aux_sym_294 T)]
  have h₃ := (aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)).trans h₁
  rw [← aux_eq_lem_5768, aux_sym_6440.eq_of_nnreal_lem_268]
  have h₄ : aux_sym_2804 (y.aux_sym_2728 ⊞₂ (k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) ≤
      aux_sym_2804 y.aux_sym_2728 + aux_sym_2804 ((k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) := by
    simpa [aux_sym_10020.aux_sym_2804] using aux_sym_10020.dist_lem_19 y.aux_sym_2728 ((k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) 0 0
  rw [aux_eq_lem_14871, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace AuxNs97.AuxNs117
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}
  (V : a.AuxNs117)

private theorem aux_le_lem_2303 (h : K.AuxNs6394) (k aux_sym_8270 ny : ℝ) (hk₁ : K.auxDef_10380 4 ≤ k)
    (hk₂ : k ≤ 2 * K.auxDef_10380 4) (hnx : aux_sym_8270 ≤ K.Q * K.auxDef_482) (hny : ny ≤ aux_sym_8270 + k) :
    K.auxDef_10380 10 * ny +
        (K.Q : ℝ) ^ 11 * K.auxDef_482 * (K.auxDef_10380 60 + k / (K.Q : ℝ) ^ 15 + K.level.auxDef_9810)
            +
        K.auxDef_10380 40 + 2 * K.auxDef_10380 9 * K.auxDef_482 + k ^ 2 / 2 +
        K.auxDef_10380 10 * (2 * aux_sym_8270 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.auxDef_10380 3 := by
  have h_step_21305 := h.aux_lt_lem_508
  have hk₀ : 0 ≤ k := (h.aux_lt_lem_1327 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.auxDef_10380 60 = K.auxDef_10380 49 := h.aux_eq_lem_4604 rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.auxDef_10380 19 = K.auxDef_10380 8 := h.aux_eq_lem_4604 rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.auxDef_10380 19 := by
    rw [div_le_iff₀ (h.aux_lt_lem_170 15)]
    have : (K.Q : ℝ) ^ 15 * K.auxDef_10380 19 = K.auxDef_10380 4 := h.aux_eq_lem_4604 rfl
    linarith
  have e₄ : K.auxDef_482 * K.level.auxDef_9810 ≤ K.auxDef_10380 60 := by
    rw [AuxNs3387.aux_eq_lem_1283, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 h_step_21305.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.auxDef_482)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.aux_lt_lem_170 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.auxDef_482 * (2 * K.auxDef_10380 19) =
      2 * K.auxDef_482 * K.auxDef_10380 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.auxDef_482 * (K.auxDef_10380 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.auxDef_9810) =
      K.auxDef_482 * ((K.Q : ℝ) ^ 11 * K.auxDef_10380 60) +
        (K.Q : ℝ) ^ 11 * K.auxDef_482 * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.auxDef_482 * K.level.auxDef_9810) := by ring
  have h_step_26782 := (h.aux_lt_lem_1327 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny h_step_26782
  have a₂ := mul_le_mul_of_nonneg_left hnx h_step_26782
  have a₃ : K.auxDef_10380 10 * (K.Q * K.auxDef_482) = K.auxDef_10380 9 * K.auxDef_482 := by
    rw [← h.aux_eq_lem_12089 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.auxDef_10380 60 := by
    rw [AuxNs3387.aux_eq_lem_1283]; gcongr; exact h.aux_le_lem_4513
  have c₁ := mul_le_mul_of_nonneg_left (h.aux_le_lem_731 (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.aux_le_lem_731 (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.aux_le_lem_731 (by norm_num : 8 < 9)) h_step_21305.le
  have c₄ := mul_le_mul_of_nonneg_left (h.aux_le_lem_731 (by norm_num : 7 < 8)) h_step_21305.le
  have h_step_17870 := mul_le_mul_of_nonneg_left (h.aux_le_lem_731 (by norm_num : 7 < 49)) h_step_21305.le
  have c₆ := h.aux_le_lem_731 (show 7 < 40 by norm_num)
  have h_step_6337 := h.aux_le_lem_731 (show 7 < 49 by norm_num)
  have h_step_3234 := h.aux_le_lem_731 (show 7 < 60 by norm_num)
  have h_step_28687 : K.auxDef_10380 7 ≤ K.auxDef_482 * K.auxDef_10380 7 :=
    le_mul_of_one_le_left (h.aux_lt_lem_1327 7).le h.aux_le_lem_4513
  have p₁ : K.auxDef_10380 4 * K.auxDef_10380 3 = K.auxDef_10380 7 * K.auxDef_482 :=
    K.aux_eq_lem_9291 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.aux_lt_lem_1327 3).le
  have h_step_15014 : 0 ≤ K.auxDef_482 * K.auxDef_10380 7 := mul_nonneg h_step_21305.le (h.aux_lt_lem_1327 7).le
  rw [f₄, e₁]
  linarith

theorem eval_lem_12 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ)))
    (hx : x.AuxNs366 a.auxDef_10619) (hw : aux_decl_877 x ≤ K.Q) :
    A.AuxNs457 (x.eval V.auxDef_2123) ∧ -d.deg (x.eval V.auxDef_2123) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, AuxNs114.auxDef_12039 K.level a.frame ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.auxDef_2123))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : aux_decl_877 x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.aux_le_lem_8804 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((aux_decl_877 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_step_33896, aux_sym_8921, B, hB, h_step_50292⟩ := AuxNs97.AuxNs1308.eval h hs V.auxDef_2123 V.auxDef_9433 _ _ x
    (hx.mono fun i hi => (V.aux_lem_13113 h hs i hi).1) hc
  have hfix := a.eval_lem_15 V.auxDef_9433 x fun i =>
    a.of_nnreal_lem_77 i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨h_step_33896, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.aux_le_lem_9047), fun P hP h_step_55255 E hE => ?_⟩⟩
  · nlinarith [h.aux_lt_lem_780]
  obtain ⟨h_step_8840, hd⟩ := h_step_50292 P hP h_step_55255
  refine ⟨(N : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval fun i => V.auxDef_9433 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).aux_sym_192 g _ = _
    rw [AuxStruct53.eq_of_nnreal_lem_290, aux_eq_lem_13833 _ g (hfix P hP h_step_8840 E hE.1 g hg)]
  · rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_279.aux_eq_lem_400, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [aux_sym_6440.AuxNs820.dist_eq_lem_60]
    exact (hd E hE).trans (aux_le_lem_7370 (by linarith [h.aux_le_lem_8344])
      (by exact_mod_cast hw))

theorem eval_le_of_nnreal_lem (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).aux_sym_10069 p = 0)
    (h_step_45986 : distLogNnrealDef_2 K a.q a.Λ a.frame ω p) (hx : x.AuxNs366 a.auxDef_10619) (hw : aux_decl_877 x ≤ K.Q) :
    AuxNs4466.auxDef_9464 d a.q p (x.eval V.auxDef_2123) ≤
      K.J * aux_sym_6129 (aux_sym_6440.aux_sym_294 (x.eval V.auxDef_2123)).aux_sym_2728 (V.rep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)).aux_sym_2728 +
        K.auxDef_10380 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, h_step_14152⟩ := V.rep_spec 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fld_1060 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β))
  generalize V.rep 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) = y at hrp hnx h_step_14152 hfin ⊢
  obtain ⟨h_step_33833, h_step_54371, h_step_6428⟩ := V.eval_lem_12 h hs x hx hw
  generalize x.eval V.auxDef_2123 = T at h_step_33833 h_step_54371 h_step_6428 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_step_34656⟩ := h.aux_le_lem_1149
  generalize ⌈K.auxDef_10380 4⌉₊ = k at hk₁ hk₂ hk₀ h_step_34656
  have hQ : 1 ≤ K.Q ^ 10 := h.aux_le_lem_542 10
  have aux_sym_8976 : K.level.AuxNs4488 y := (hrp.1.aux_lem_30855 h hQ).low h
  have hind := AuxNs3387.nnreal_lem_14 h k h_step_33833 h_step_54371 h_step_34656 hrp.1
  have h_step_54121 : K.level.AuxNs4488 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := h_step_45986 y (hrp.mono h (h.aux_le_lem_2386 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_25942, -, -, h_step_30786, -⟩ :=
    AuxNs114.aux_lem_27620 aux_lem_26229 aux_lem_15950 AuxNs6801.aux_lem_16667
  have hπ : 0 ≤ K.π := h.aux_sym_10912.1.le
  have hμ := h.aux_le_lem_9047
  have h_step_4158 := h_step_30786 K.level a.frame y _ _ _ (K.auxDef_10380 60) (10 * K.π) K.μ (hrp.aux_sym_1785 h) le_rfl
    (by push_cast; linarith) (by simp)
  have h_step_37285 := h_step_30786 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_step_6428 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.auxDef_1307 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.aux_le_lem_5181 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.aux_le_lem_4665 9) hμ
    linarith [h.aux_sym_5341.2.1]
  have h_step_45126 := h_step_30786 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (h_step_25942 K.level a.frame y _ _ _ _ _ _ h_step_4158 h_step_37285 aux_sym_8976 h_step_54121) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.aux_lt_lem_1327 60).le (by positivity)) (Real.sqrt_nonneg _)) h_step_45126
  have h_step_53081 : k ≤ K.level.aux_sym_1745 :=
    h_step_34656.trans ((Nat.le_mul_of_pos_left _ (h.aux_le_lem_542 60)).trans h.low.1)
  have aux_sym_1520 := log_le_of_dist_nnreal_lem d K.level.aux_sym_9712.box K.level.fld_1139 h_step_53081 hfin aux_sym_8976.2.1
      h_step_33833 a.aux_sym_10069 hp
    h.aux_lt_lem_956.le (h.aux_lt_lem_1327 10).le hdist (hb y) htop h_step_14152
  have hC : K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) * Real.log (2 * K.level.aux_sym_1745) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.aux_sym_1745 := by exact_mod_cast K.level.fld_1139
    have aux_sym_5417 : Real.log (2 * K.level.aux_sym_1745) ≤ 2 * K.level.aux_sym_1745 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) * Real.log (2 * K.level.aux_sym_1745)
        ≤ K.level.aux_sym_9884 * K.level.aux_sym_1745 * (2 * K.level.aux_sym_1745) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg K.level.aux_sym_9712.nonneg (by linarith))
      _ = 2 * K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.aux_sym_2476
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (aux_le_lem_2303 h k _ _ hk₁ hk₂ hnx
    (nnreal_le_lem_67 y T k)) h.aux_lt_lem_956.le
  have aux_sym_6778 : √(8 * (K.level.aux_sym_1745 : ℝ) * K.level.η) = K.level.auxDef_9810 := rfl
  rw [aux_sym_6778] at aux_sym_1520
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end AuxNs97.AuxNs117

end aux_sym_4781.AuxStruct286
