import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableDefs4
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableLe66
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterEnnrealLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_eq_lem_7286 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) :
    u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem nnreal_le_lem_60 {A : AuxStruct6} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    aux_sym_2804 (y ⊞₂ (k : ℝ≥0) • aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 + k := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have h₁ : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ≤ 1 := by
    have h₂ := (aux_sym_6440.aux_sym_630 T).trans_eq hm
    rw [← aux_sym_6440.aux_eq_lem_10643] at h₂
    nlinarith [aux_sym_6881 (aux_sym_6440.aux_sym_294 T)]
  have h₃ := (aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)).trans h₁
  rw [← aux_eq_lem_7286, aux_sym_6440.eq_of_nnreal_lem_268]
  have h₄ : aux_sym_2804 (y.aux_sym_2728 ⊞₂ (k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) ≤
      aux_sym_2804 y.aux_sym_2728 + aux_sym_2804 ((k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) := by
    simpa [aux_sym_10020.aux_sym_2804] using aux_sym_10020.dist_lem_19 y.aux_sym_2728 ((k : ℝ≥0) • (aux_sym_6440.aux_sym_294 T).aux_sym_2728) 0 0
  rw [aux_eq_lem_14871, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem aux_le_lem_2303 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) (k aux_sym_8270 ny : ℝ)
    (hk₁ : K.aux_sym_5656 4 ≤ k) (hk₂ : k ≤ 2 * K.aux_sym_5656 4) (hnx : aux_sym_8270 ≤ K.Q * K.lam) (hny : ny ≤ aux_sym_8270 + k) :
    K.aux_sym_5656 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.aux_sym_5656 60 + k / (K.Q : ℝ) ^ 15 + K.S.aux_sym_79) + K.aux_sym_5656 40 +
      2 * K.aux_sym_5656 9 * K.lam + k ^ 2 / 2 + K.aux_sym_5656 10 * (2 * aux_sym_8270 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.aux_sym_5656 3 := by
  have aux_sym_6910 := hK.aux_sym_9855
  have aux_sym_6142 : 0 ≤ k := (hK.aux_lt_lem_457 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 60 = K.aux_sym_5656 49 := hK.aux_eq_lem_9808 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.aux_sym_5656 19 = K.aux_sym_5656 8 := hK.aux_eq_lem_9808 rfl
  have aux_sym_7858 : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.aux_sym_5656 19 := by
    rw [div_le_iff₀ (hK.aux_lt_lem_883 15)]
    have : (K.Q : ℝ) ^ 15 * K.aux_sym_5656 19 = K.aux_sym_5656 4 := hK.aux_eq_lem_9808 rfl
    linarith
  have aux_sym_755 : K.lam * K.S.aux_sym_79 ≤ K.aux_sym_5656 60 :=
    calc K.lam * K.S.aux_sym_79 ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 aux_sym_6910.le
      _ = K.aux_sym_5656 60 := by rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]; ring
  have f1 := mul_le_mul_of_nonneg_left aux_sym_7858 (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left aux_sym_755 (hK.aux_lt_lem_883 11).le
  have aux_sym_2616 : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.aux_sym_5656 19) = 2 * K.lam * K.aux_sym_5656 8 := by rw [← e2]; ring
  have aux_sym_9157 : (K.Q : ℝ) ^ 11 * K.lam * (K.aux_sym_5656 60 + k / (K.Q : ℝ) ^ 15 + K.S.aux_sym_79) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.aux_sym_5656 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.aux_sym_79) := by ring
  have aux_sym_10327 := (hK.aux_lt_lem_457 10).le
  have a1 := mul_le_mul_of_nonneg_left hny aux_sym_10327
  have a2 := mul_le_mul_of_nonneg_left hnx aux_sym_10327
  have h_step_43820 : (K.Q : ℝ) * K.aux_sym_5656 10 = K.aux_sym_5656 9 := hK.aux_eq_lem_13852 9
  have a3 : K.aux_sym_5656 10 * (K.Q * K.lam) = K.aux_sym_5656 9 * K.lam := by rw [← h_step_43820]; ring
  have aux_sym_6438 := mul_le_mul_of_nonneg_left hk₂ aux_sym_6142
  have aux_sym_8407 : 1 / (K.Q : ℝ) ^ 60 ≤ K.aux_sym_5656 60 := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]; gcongr; exact hK.aux_le_lem_6335
  have c1 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 3 < 4 by norm_num)) aux_sym_6142
  have c2 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 3 < 10 by norm_num)) aux_sym_6142
  have aux_sym_10146 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 8 < 9 by norm_num)) aux_sym_6910.le
  have aux_sym_10046 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 7 < 8 by norm_num)) aux_sym_6910.le
  have aux_sym_4544 := mul_le_mul_of_nonneg_left (hK.aux_le_lem_760 (show 7 < 49 by norm_num)) aux_sym_6910.le
  have aux_sym_6327 := hK.aux_le_lem_760 (show 7 < 40 by norm_num)
  have aux_sym_6317 := hK.aux_le_lem_760 (show 7 < 49 by norm_num)
  have aux_sym_4986 := hK.aux_le_lem_760 (show 7 < 60 by norm_num)
  have aux_sym_9575 : K.aux_sym_5656 7 ≤ K.lam * K.aux_sym_5656 7 := le_mul_of_one_le_left (hK.aux_lt_lem_457 7).le hK.aux_le_lem_6335
  have p1 : K.aux_sym_5656 4 * K.aux_sym_5656 3 = K.aux_sym_5656 7 * K.lam := aux_sym_190.AuxNs2514.aux_eq_lem_7133 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.aux_lt_lem_457 3).le
  have aux_sym_6475 : 0 ≤ K.lam * K.aux_sym_5656 7 := mul_nonneg aux_sym_6910.le (hK.aux_lt_lem_457 7).le
  rw [aux_sym_9157, e1]
  linarith

theorem aux_lem_11476 : auxDef_4932 := by
  intro h_step_55572 hMk h_step_52766 h_step_18403 h_step_6070 A n ι _ _ K dep τ a hK hS V ω p x hω hp h_step_2240 hx aux_sym_2965
  have hM := hMk K hK
  have hR := h_step_52766 K hK a.F (K.aux_sym_6674 (AuxStruct196 dep))
  have aux_sym_9614 := h_step_55572 K.S a.F
  obtain ⟨-, hrp, -, hnx, h_step_14152⟩ := V.rep 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β))
  generalize V.x 0 (fun β => ω (G.aux_sym_788.aux_sym_73 β)) = y at hrp hnx h_step_14152 hfin ⊢
  obtain ⟨h_step_33833, h_step_54371, h_step_6428⟩ := h_step_18403 a hK hS V x hx aux_sym_2965
  generalize x.eval V.val = T at h_step_33833 h_step_54371 h_step_6428 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_step_34656⟩ := hK.aux_le_lem_3465
  generalize ⌈K.aux_sym_5656 4⌉₊ = k at hk₁ hk₂ hk₀ h_step_34656
  have h_step_33051 : 1 ≤ K.Q ^ 10 := hK.aux_le_lem_971 10
  have h_step_16083 : K.AuxNs1457 1 y := hrp.1
  have aux_sym_8976 : K.S.AuxNs1402 y := hM.fld_2728 _ (hM.mid 1 y h_step_16083 h_step_33051)
  have hind := hM.ind k T y h_step_33833 h_step_54371 h_step_34656 h_step_16083
  have h_step_54121 : K.S.AuxNs1402 ((k : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := hM.fld_2728 _ hind.1
  have h_step_33099 : K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) y (K.aux_sym_5656 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.aux_le_lem_9100 (by norm_num : 50 ≤ 60)) (by norm_num) h_step_33051
  obtain ⟨hdist, hb⟩ := h_step_2240 y h_step_33099
  have hπ : 0 ≤ K.π := hK.aux_sym_10912.1.le
  have hμ := hK.aux_le_lem_9047
  have h_step_4158 := aux_sym_9614.mono y _ _ _ (K.aux_sym_5656 60) (10 * K.π) K.μ (hR.aux_sym_1785 _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have h_step_37285 := aux_sym_9614.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_step_6428 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.aux_sym_5341 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.aux_le_lem_2126 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.aux_le_lem_73 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.aux_le_lem_73 20) hK.aux_sym_5341.1
    linarith [hK.aux_sym_5341.2.1]
  have h_step_45126 := aux_sym_9614.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (aux_sym_9614.box y _ _ _ _ _ _ h_step_4158 h_step_37285 aux_sym_8976 h_step_54121) le_rfl le_rfl hm
  have he0 : 0 ≤ K.aux_sym_5656 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.aux_sym_79 :=
    add_nonneg (add_nonneg (hK.aux_lt_lem_457 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 h_step_45126
  have h_step_53081 : k ≤ K.S.aux_sym_4644 :=
    h_step_34656.trans ((Nat.le_mul_of_pos_left _ (hK.aux_le_lem_971 200)).trans hK.low.1)
  have aux_sym_1520 := h_step_6070 K.S.c₀ K.J (K.aux_sym_5656 10) _ _ a.q a.Λ p y T K.S.aux_sym_4644 k K.S.aux_sym_8186.twist K.S.one_le h_step_53081 hfin
    aux_sym_8976.2.1 h_step_33833 a.aux_sym_10069 hp hK.aux_lt_lem_956.le (hK.aux_lt_lem_457 10).le hdist (hb y) htop h_step_14152
  have hC : K.S.c₀ * (K.S.aux_sym_4644 : ℝ) * Real.log (2 * K.S.aux_sym_4644) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.aux_sym_4644 := by exact_mod_cast K.S.one_le
    have aux_sym_5417 : Real.log (2 * K.S.aux_sym_4644) ≤ 2 * K.S.aux_sym_4644 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.aux_sym_4644 : ℝ) * Real.log (2 * K.S.aux_sym_4644) ≤ K.S.c₀ * K.S.aux_sym_4644 * (2 * K.S.aux_sym_4644) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg K.S.aux_sym_8186.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.aux_sym_9945
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (aux_le_lem_2303 hK k _ _ hk₁ hk₂ hnx
    (nnreal_le_lem_60 y T k)) hK.aux_lt_lem_956.le
  have h_step_17142 : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ h_step_17142
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
