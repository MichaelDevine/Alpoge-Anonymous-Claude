import Proofs.General.TraceLogNnrealEq
import Proofs.ZMod.ZmodNnrealFinset2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem aux_le_lem_2206 (A : aux_sym_279) (q : Nat.Primes) (T : A.M.Sub Unit) :
    aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
  have hm := (A.pl q).aux_sym_1852
  refine (aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)).trans ((sq_le_one_iff₀ (aux_sym_6881 _)).1 ?_)
  exact (aux_sym_6440.aux_eq_lem_10643 T).trans_le ((aux_sym_6440.aux_sym_630 T).trans_eq hm)

private theorem dist_log_le_lem_34 {A : aux_sym_279} (d : AuxNs273 A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).aux_sym_10069 p = 0) {T T' : A.M.Sub Unit} (aux_sym_8921 : d.deg T' = d.deg T) :
    AuxNs4466.auxDef_9464 d q p T - Real.log (q : ℕ) * (√(AuxStruct315.aux_decl_247 T T') * dist p AuxNs423.o) ≤
        AuxNs4466.auxDef_9464 d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((AuxNs4466.aux_lem_27171.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [AuxNs4466.auxDef_9464, aux_sym_8921]
  linarith

private theorem log_le_lem_546 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}
    (h : K.AuxNs6394) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.auxDef_10380 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.aux_lt_lem_170 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J) :=
        mul_le_mul hs hr (mul_nonneg aux_sym_5417 hr0) (by positivity)
    _ = K.auxDef_10380 7 * K.J := by
        rw [K.aux_eq_lem_1283, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem le_of_nnreal_lem_191 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : AuxNs97 K dep τ} (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) {T T' : A.M.Sub Unit}
    {U : zmodDef_171 A n (AuxStruct196 dep)} (hT : a.AuxNs1308 T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.AuxNs1308 T' U (1 / (K.Q : ℝ) ^ 32) 3) : AuxStruct315.aux_decl_247 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.aux_le_lem_8804 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have h_step_14821 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.aux_lt_lem_170 32) (h.aux_le_lem_3917 (by norm_num))
  have h_step_38790 := h.aux_le_lem_4366 zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.aux_le_lem_6806 h hs hT' hc]

namespace AuxNs97.AuxNs117
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : AuxNs97 K dep τ}
  (V : a.AuxNs117)

theorem eval_le_lem_3 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (z : ι → ℤ)
    (x : aux_sym_7815 (G.AuxNs470 dep (ι → ℤ))) (hz : a.AuxNs331 z) (hx : x.AuxNs366 a.auxDef_10619)
    (hw : aux_decl_877 x ≤ K.Q) : a.auxDef_9464 z (x.eval V.auxDef_2123) ≤ K.auxDef_10380 2 * K.J := by
  obtain ⟨h_step_33896, aux_sym_8921, h_step_17052⟩ := V.eval_lem_12 h hs x hx hw
  set T := x.eval V.auxDef_2123
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 T
  have hy : K.AuxNs3167 y := (AuxNs3387.nnreal_lem_14 h 1 h_step_33896 aux_sym_8921 h.aux_le_lem_9556
    ((AuxNs3387.aux_lem_14933 h).mono h zero_le_one)).1
  have h_step_45126 : AuxNs114.auxDef_12039 K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine aux_lem_4909 K.level a.aux_sym_662.1 (a.aux_sym_3615 z hz) ?_
    refine AuxNs114.aux_sym_4109 aux_lem_15950 K.level a.frame y _ _ _ _ _ _ (h_step_17052 1)
      (by norm_num) (by linarith [h.aux_sym_10912.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.aux_le_lem_3917 (by norm_num)) h.aux_le_lem_9047
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) h_step_45126
  have hΛ : (A.pl a.q).aux_sym_10069 (g • a.Λ) = 0 := (A.aux_eq_lem_12039 a.q g a.Λ).1.trans a.aux_sym_10069
  have h_step_35907 := (AuxNs4466.aux_lem_27171.aux_sym_1397 A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toAuxStruct53.aux_sym_192 g (g⁻¹ • y) = y from smul_inv_smul g y,
    (AuxNs4466.aux_lem_27171.aux_sym_5842 A d a.q _ hΛ).1] at h_step_35907
  have hn : aux_sym_2804 (g⁻¹ • y).aux_sym_2728 ≤ 1 := by
    rw [AuxNs3387.aux_eq_lem_16174 g⁻¹ hy.1, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    simpa using aux_le_lem_2206 A a.q T
  have aux_sym_5952 := h.aux_lt_lem_956
  have e₁ : K.auxDef_10380 10 * K.J * aux_sym_2804 (g⁻¹ • y).aux_sym_2728 ≤ K.auxDef_10380 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.aux_lt_lem_1327 10) aux_sym_5952).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J * (1 / (K.Q : ℝ) ^ 15) = K.auxDef_10380 4 * K.J := by
    have := (h.aux_lt_lem_170 4).ne'
    rw [K.aux_eq_lem_1283, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.auxDef_10380 10 + K.auxDef_10380 4 + K.auxDef_10380 40 ≤ K.auxDef_10380 2 := by
    linarith [h.aux_le_lem_2386 (i := 4) (j := 10) (by norm_num),
      h.aux_le_lem_2386 (i := 4) (j := 40) (by norm_num),
      h.aux_le_lem_731 (i := 2) (j := 4) (by norm_num), h.aux_lt_lem_1327 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ aux_sym_5952.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at h_step_35907
  change AuxNs4466.auxDef_9464 d a.q (g • a.Λ) T ≤ _
  linarith

theorem aux_le_lem_8009 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (z : ι → ℤ) (x : G.AuxNs470 dep (ι → ℤ)) (hz : a.AuxNs331 z) (hx : a.auxDef_10619 x)
    (h_step_49023 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ expDef_76 K a.q a.fld_2222 x.y)) :
    -(K.auxDef_10380 2 * K.J) ≤ a.auxDef_9464 z (V.auxDef_2123 x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have h_step_55425 : -(K.auxDef_10380 4 * K.J) ≤ AuxNs4466.auxDef_9464 d a.q a.Λ T₀ := V.fld_117 _ _ _
      hW.1
  have h_step_46447 : a.AuxNs331 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have aux_sym_3753 : ∀ T, AuxNs4466.auxDef_12378 A (a.move 0) T = T := fun T => by
    rw [a.aux_sym_10017]
    exact A.act.one Unit T
  have aux_sym_6778 := V.le_of_nnreal_lem_81 h hs
  have aux_sym_4786 := aux_sym_6778 (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.aux_sym_3615 0 h_step_46447)
  simp only [aux_sym_3753] at aux_sym_4786
  have hinv : ∀ g : aux_sym_4202, AuxNs4466.auxDef_9464 d a.q (g • a.Λ) (AuxNs4466.auxDef_12378 A g T₀) =
      AuxNs4466.auxDef_9464 d a.q a.Λ T₀ :=
    fun g => (AuxNs4466.aux_lem_27171.aux_sym_1397 A d a.q g a.Λ).2.1 T₀ aux_sym_4786.1.1
  have aux_sym_8921 : ∀ g : aux_sym_4202, d.deg (AuxNs4466.auxDef_12378 A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ aux_sym_4786.1.1
  have aux_sym_5952 := h.aux_lt_lem_956
  have hsum : K.auxDef_10380 4 + K.auxDef_10380 7 + K.auxDef_10380 10 ≤ K.auxDef_10380 2 := by
    linarith [h.aux_le_lem_2386 (i := 4) (j := 7) (by norm_num),
      h.aux_le_lem_2386 (i := 4) (j := 10) (by norm_num),
      h.aux_le_lem_731 (i := 2) (j := 4) (by norm_num), h.aux_lt_lem_1327 4]
  have h_step_40698 := mul_le_mul_of_nonneg_right hsum aux_sym_5952.le
  have h7 := mul_pos (h.aux_lt_lem_1327 7) aux_sym_5952
  have h_step_42554 := mul_pos (h.aux_lt_lem_1327 10) aux_sym_5952
  change -(K.auxDef_10380 2 * K.J) ≤ AuxNs4466.auxDef_9464 d a.q (a.move z • a.Λ)
      (AuxNs4466.auxDef_12378 A (a.move x.y) T₀)
  rcases h_step_49023 with hy | ⟨hy, hst⟩ | ⟨h_step_18726, aux_sym_4595⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, aux_sym_3753]
    have hd := le_of_nnreal_lem_191 h hs ((aux_sym_6778 (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.aux_sym_3615 z hz)).2 hst) (aux_sym_4786.2 hst)
    have hc := dist_log_le_lem_34 d ((A.aux_eq_lem_12039 a.q (a.move z) a.Λ).1.trans a.aux_sym_10069)
      (aux_sym_8921 (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) AuxNs423.o = dist a.Λ AuxNs423.o := by
      calc dist (a.move z • a.Λ) AuxNs423.o
          = dist (a.move z • a.Λ) (a.move z • (AuxNs423.o : A.X a.q)) := by
            rw [(A.aux_eq_lem_12039 a.q (a.move z) AuxNs423.o).2]
        _ = dist a.Λ AuxNs423.o := dist_smul _ _ _
    have hm := log_le_lem_546 h hd (r := dist (a.move z • a.Λ) AuxNs423.o) dist_nonneg
      (by rw [hdist]; exact a.aux_sym_10973)
    linarith
  · rw [h_step_18726, a.aux_sym_10017, one_smul]
    obtain ⟨g, h_step_32297, hoff⟩ := a.small x.y aux_sym_4595
    have hd := le_of_nnreal_lem_191 h hs (aux_sym_6778 g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (aux_sym_6778 (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.aux_sym_3615 x.y hxa)).1
    have hc := dist_log_le_lem_34 d a.aux_sym_10069 ((aux_sym_8921 (a.move x.y)).trans (aux_sym_8921 g).symm)
    have hm := log_le_lem_546 h hd (r := dist a.Λ AuxNs423.o) dist_nonneg a.aux_sym_10973
    have aux_sym_4717 := (abs_le.1 ((AuxNs4466.aux_lem_27171.lipschitz A d a.q a.Λ (g • a.Λ) a.aux_sym_10069
      ((A.aux_eq_lem_12039 a.q g a.Λ).1.trans a.aux_sym_10069)).1 (AuxNs4466.auxDef_12378 A g T₀))).1
    rw [hinv, dist_comm] at aux_sym_4717
    linarith

end AuxNs97.AuxNs117

end aux_sym_4781.AuxStruct286
