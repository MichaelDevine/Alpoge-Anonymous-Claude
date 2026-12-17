import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem dist_log_le_lem_10 (t2 : aux_sym_1183) {A : aux_sym_279} (d : AuxNs273 A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).aux_sym_10069 p = 0) {T T' : A.M.Sub Unit} (aux_sym_8921 : d.deg T' = d.deg T) :
    AuxNs3026 d q p T - Real.log (q : ℕ) * (√(AuxStruct315.aux_decl_247 T T') * dist p AuxNs423.o) ≤ AuxNs3026 d q p T' := by
  have h := (t2 A d q p p hp hp).2.2.1 T T'
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 aux_sym_5417
  rw [mul_sub] at hb
  simp only [AuxNs3026, aux_sym_8921]
  linarith

theorem log_le_lem_546 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n} (hN : K.AuxNs2514) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.aux_sym_5656 7 * K.J := by
  have hQ := hN.aux_lt_lem_883 15
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have aux_sym_5952 := hN.aux_lt_lem_956
  have hl := hN.aux_sym_9855
  have h_step_21241 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_step_46257 := (hN.aux_lt_lem_883 8).ne'
  have h_step_21577 := (hN.aux_lt_lem_883 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg aux_sym_5417 hr0) (by positivity)
    _ = K.aux_sym_5656 7 * K.J := by
        rw [aux_sym_190.aux_sym_5656, aux_sym_190.lam, h_step_21241]
        field_simp

theorem le_of_nnreal_lem_20 (aux_sym_8248 : AuxNs6771) {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ) (hN : K.AuxNs2514)
    (hS : AuxNs38 K dep τ) {T T' : A.M.Sub Unit} {U : auxDef_1434 A n (AuxStruct196 dep)}
    (h : a.AuxNs915 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.AuxNs915 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    AuxStruct315.aux_decl_247 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (aux_sym_8248 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_step_14821 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.aux_lt_lem_883 32) (hN.aux_le_lem_42 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 := hN.aux_le_lem_17 zero_le_one (by norm_num)
  have h_step_38790 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.aux_lt_lem_883 30) (hN.aux_le_lem_42 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.aux_lt_lem_883 32)).le
  linarith

theorem aux_le_lem_5535 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : aux_sym_190 d n} (hN : K.AuxNs2514) :
    K.aux_sym_5656 4 * K.J + K.aux_sym_5656 7 * K.J + K.aux_sym_5656 10 * K.J ≤ K.aux_sym_5656 2 * K.J := by
  have h1 := hN.aux_le_lem_9100 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.aux_le_lem_9100 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.aux_le_lem_760 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.aux_lt_lem_457 4
  have h := mul_le_mul_of_nonneg_right (show K.aux_sym_5656 4 + K.aux_sym_5656 7 + K.aux_sym_5656 10 ≤ K.aux_sym_5656 2 by linarith) hN.aux_lt_lem_956.le
  rw [add_mul, add_mul] at h
  exact h

theorem aux_lem_18453 : auxDef_3333 := by
  intro aux_sym_8572 aux_sym_8248 aux_sym_5955 A d n ι _ _ K dep τ a hN hS V z x hz hx h_step_49023
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  set l := V.aux_sym_5807 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_step_55425 : -(K.aux_sym_5656 4 * K.J) ≤ AuxNs3026 d a.q a.Λ T₀ := V.aux_sym_10867 _ _ _ hb
  have h_step_46447 : a.aux_sym_7570 0 := fun i => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := aux_sym_5955 a hN hS V
  have aux_sym_3753 : ∀ T, aux_decl_657 A (a.mv 0) T = T := fun T => by
    rw [a.aux_sym_4690]
    exact A.act.one Unit T
  have h_step_33896 : A.AuxNs457 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.fld_1858 0 h_step_46447)).1.1
    rwa [aux_sym_3753] at this
  have hinv : ∀ g : aux_sym_4202, AuxNs3026 d a.q (g • a.Λ) (aux_decl_657 A g T₀) = AuxNs3026 d a.q a.Λ T₀ :=
    fun g => (aux_sym_8572.exact.t1 A d a.q g a.Λ).2.1 T₀ h_step_33896
  have aux_sym_8921 : ∀ g : aux_sym_4202, d.deg (aux_decl_657 A g T₀) = d.deg T₀ := fun g => d.act g T₀ h_step_33896
  have hvol : ∀ g : aux_sym_4202, (A.pl a.q).aux_sym_10069 (g • a.Λ) = 0 := fun g => (A.aux_eq_lem_12039 a.q g a.Λ).1.trans a.aux_sym_10069
  have hsum := aux_le_lem_5535 hN
  have aux_sym_5952 := hN.aux_lt_lem_956
  have h_step_40939 := hN.aux_lt_lem_457 7
  have h_step_28178 := hN.aux_lt_lem_457 10
  have h_step_27170 := mul_pos h_step_28178 aux_sym_5952
  show -(K.aux_sym_5656 2 * K.J) ≤ AuxNs3026 d a.q (a.mv z • a.Λ) (aux_decl_657 A (a.mv x.y) T₀)
  rcases h_step_49023 with hy | ⟨hy, hst⟩ | ⟨h_step_18726, aux_sym_4595⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, aux_sym_3753]
    have aux_sym_9572 := (hv1 (a.mv z) z x.s x.t l hW (a.fld_1858 z hz)).2 hst
    have aux_sym_4786 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.fld_1858 0 h_step_46447)).2 hst
    rw [aux_sym_3753] at aux_sym_4786
    have hd : AuxStruct315.aux_decl_247 (aux_decl_657 A (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 := le_of_nnreal_lem_20 aux_sym_8248 a hN hS aux_sym_9572 aux_sym_4786
    have hc := dist_log_le_lem_10 aux_sym_8572.exact.t2 d (hvol (a.mv z)) (T := aux_decl_657 A (a.mv z) T₀) (T' := T₀)
      (aux_sym_8921 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) AuxNs423.o = dist a.Λ AuxNs423.o := by
      calc dist (a.mv z • a.Λ) AuxNs423.o = dist (a.mv z • a.Λ) (a.mv z • (AuxNs423.o : A.X a.q)) := by
            rw [(A.aux_eq_lem_12039 a.q (a.mv z) AuxNs423.o).2]
        _ = dist a.Λ AuxNs423.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) AuxNs423.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.aux_sym_10973
    have hm : Real.log (a.q : ℕ) * (√(AuxStruct315.aux_decl_247 (aux_decl_657 A (a.mv z) T₀) T₀) * dist (a.mv z • a.Λ) AuxNs423.o) ≤
        K.aux_sym_5656 7 * K.J := log_le_lem_546 hN hd dist_nonneg hlip
    have hc' : AuxNs3026 d a.q a.Λ T₀ - Real.log (a.q : ℕ) * (√(AuxStruct315.aux_decl_247 (aux_decl_657 A (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) AuxNs423.o) ≤ AuxNs3026 d a.q (a.mv z • a.Λ) T₀ := hc
    clear hv1 aux_sym_9572 aux_sym_4786 hc hlip hdist hinv aux_sym_8921 hvol aux_sym_3753 h_step_33896
    linarith
  · rw [h_step_18726, a.aux_sym_4690, one_smul]
    obtain ⟨h, h_step_3438, hoff⟩ := a.small x.y aux_sym_4595
    have h_step_6216 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_step_7668 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.fld_1858 x.y hxa)).1
    have hd : AuxStruct315.aux_decl_247 (aux_decl_657 A h T₀) (aux_decl_657 A (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      le_of_nnreal_lem_20 aux_sym_8248 a hN hS h_step_6216 h_step_7668
    have hc := dist_log_le_lem_10 aux_sym_8572.exact.t2 d a.aux_sym_10069 (T := aux_decl_657 A h T₀) (T' := aux_decl_657 A (a.mv x.y) T₀)
      ((aux_sym_8921 (a.mv x.y)).trans (aux_sym_8921 h).symm)
    have hm := log_le_lem_546 hN hd dist_nonneg a.aux_sym_10973
    have aux_sym_4717 := (aux_sym_8572.exact.t2 A d a.q a.Λ (h • a.Λ) a.aux_sym_10069 (hvol h)).1 (aux_decl_657 A h T₀)
    rw [hinv, dist_comm] at aux_sym_4717
    have h_step_27897 := (abs_le.1 aux_sym_4717).1
    clear hv1 h_step_6216 h_step_7668 hoff hinv aux_sym_8921 hvol aux_sym_3753 h_step_33896 aux_sym_4717
    linarith

end aux_sym_5167.E.AuxStruct286
