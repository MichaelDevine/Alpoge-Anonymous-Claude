module
public import Proofs.Metric.ZmodDistSqrtLe2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_10207.AuxNs124
open aux_sym_9833 aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem zmod_sum_le_of_dist_lem_2 {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h_step_28292 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ h_step_15948 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.auxDef_6224 P T₀ ⊞₂ A.auxDef_6224 P h_step_15948 = 0)
    (hF : ∀ v, A.auxDef_6224 P F₁ ⊞₂ A.auxDef_6224 P (F₂ v) = A.auxDef_6224 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : AuxNs2652 y R) (hx : ∀ v, AuxNs2652 (x v) R) {δ : ℝ} (h_step_33282 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - D.aux_sym_228.aux_sym_92)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_3825 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (hr : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ r) :
    ∑ v : ZMod P, aux_sym_83 P D.aux_sym_228 v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_34691
  have h_step_50089 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_step_18868 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_50089.le
  have h_step_11201 : κ * lo = hi := by rw [h_step_34691]; field_simp
  have hr0 : 0 ≤ r := le_trans (aux_sym_10020.aux_sym_6881 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, aux_sym_83 P D.aux_sym_228 w q ≤ κ * aux_sym_83 P D.aux_sym_228 ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : aux_sym_7243 P × aux_sym_7243 P := (aux_sym_4640 P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with h_step_493
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := aux_sym_6016 P D.aux_sym_228 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_step_38948 : aux_sym_2804 H ≤ r := by
      have h_step_25479 := aux_eq_lem_7280 P D.aux_sym_228 hp hp'
      have h1 : aux_sym_2804 H ^ 2 = aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
        rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, hH, h_step_25479]
      have ha := aux_sym_10020.aux_sym_6881 H
      have hb' := aux_sym_10020.aux_sym_6881 (D.aux_sym_228.aux_sym_347 (0, 1))
      nlinarith
    have hI := zmod_sum_le_lem_2 P D.aux_sym_228 hy q hp
    have h_step_41930 := zmod_le_lem_18 P D.aux_sym_228 ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := sum_le_lem_154 P D hp h_step_15948
    have h_step_12530 := aux_sym_10020.aux_lem_27896 H (A.auxDef_6224 P T₀) (A.auxDef_6224 P h_step_15948)
    rw [hT, aux_sym_10020.aux_eq_zero_lem_235] at h_step_12530
    have h_step_30878 := aux_sym_10020.aux_lem_27896 H (A.auxDef_6224 P F₁) (A.auxDef_6224 P (F₂ v'))
    rw [hF v'] at h_step_30878
    have hy1 : |aux_sym_6129 H (A.auxDef_6224 P y) - aux_sym_6129 H (A.auxDef_6224 P (hi • F₁))| ≤ aux_sym_2804 H * dist (A.auxDef_6224 P y) (A.auxDef_6224 P (hi • F₁)) :=
      aux_sym_10020.aux_le_lem_3977 _ _ _
    have hx1 : |aux_sym_6129 H (A.auxDef_6224 P (x v')) - aux_sym_6129 H (A.auxDef_6224 P (lo • F₂ v'))| ≤
        aux_sym_2804 H * dist (A.auxDef_6224 P (x v')) (A.auxDef_6224 P (lo • F₂ v')) := aux_sym_10020.aux_le_lem_3977 _ _ _
    have hdy : dist (A.auxDef_6224 P y) (A.auxDef_6224 P (hi • F₁)) ≤ δ := le_trans (aux_sym_4249.aux_sym_1256.aux_lem_20003 P _ _) h_step_33282
    have hdx : dist (A.auxDef_6224 P (x v')) (A.auxDef_6224 P (lo • F₂ v')) ≤ δ :=
      le_trans (aux_sym_4249.aux_sym_1256.aux_lem_20003 P _ _) (hxd v')
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hy1
    rw [aux_sym_279.eq_of_nnreal_lem_449] at hdy
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hx1
    rw [aux_sym_279.eq_of_nnreal_lem_449] at hdx
    have hny : aux_sym_2804 H * dist (A.auxDef_6224 P y) (hi • A.auxDef_6224 P F₁) ≤ r * δ :=
      mul_le_mul h_step_38948 hdy dist_nonneg hr0
    have hnx : aux_sym_2804 H * dist (A.auxDef_6224 P (x v')) (lo • A.auxDef_6224 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_step_38948 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * aux_sym_6129 H (A.auxDef_6224 P (F₂ v')) ≥ α₂ - aux_sym_83 P D.aux_sym_228 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * aux_sym_6129 H (A.auxDef_6224 P (F₂ v')) ≥
        κ * (α₂ - aux_sym_83 P D.aux_sym_228 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_step_18868
      rw [← h_step_11201]; nlinarith [this]
    have hbt : aux_sym_6129 H (A.auxDef_6224 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * aux_sym_6129 H (A.auxDef_6224 P F₁) ≤ (hi : ℝ) * (b - aux_sym_6129 H (A.auxDef_6224 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_step_41930, hy2, hny, hc', ha]
  have aux_sym_5270 : ∑ w, aux_sym_83 P D.aux_sym_228 w q ≤ κ * aux_sym_83 P D.aux_sym_228 0 q + o' := by simpa using key 0
  have aux_sym_5336 : ∑ w, aux_sym_83 P D.aux_sym_228 w q ≤ κ * aux_sym_83 P D.aux_sym_228 1 q + o' := by simpa using key 1
  have aux_sym_3145 : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have h_step_10244 : aux_sym_83 P D.aux_sym_228 0 q + aux_sym_83 P D.aux_sym_228 1 q ≤ ∑ w, aux_sym_83 P D.aux_sym_228 w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => aux_le_lem_9833 P D.aux_sym_228 w q)
    rwa [Finset.sum_pair aux_sym_3145] at this
  have hm0 := aux_le_lem_9833 P D.aux_sym_228 0 q
  have hm1 := aux_le_lem_9833 P D.aux_sym_228 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (aux_sym_83 P D.aux_sym_228 0 q) (aux_sym_83 P D.aux_sym_228 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right h_step_28292 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right h_step_28292 hm1
    linarith

theorem zmod_sum_le_of_dist_lem {k : ℕ} (hk : 1 ≤ k) (D : aux_sym_10033.AuxStruct29 A.M k) (h_step_6667 : aux_sym_10033.AuxStruct29 A.M (k + 1))
    (aux_sym_4569 : Fin 2 → aux_sym_10033.AuxStruct29 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_6667.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_6667.z w.castSucc = D.z w)
    (h_step_21673 : ∀ w : Fin k, h_step_6667.R w.castSucc = D.R w)
    (h_step_13826 : ∀ v (w : Fin k), (aux_sym_4569 v).g w.castSucc = D.g w) (aux_sym_6080 : ∀ v (w : Fin k), (aux_sym_4569 v).z w.castSucc = D.z w)
    (h_step_37551 : ∀ v (w : Fin k), (aux_sym_4569 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_step_28292 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ h_step_15948 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.auxDef_6224 P T₀ ⊞₂ A.auxDef_6224 P h_step_15948 = 0)
    (hF : ∀ v, A.auxDef_6224 P F₁ ⊞₂ A.auxDef_6224 P (F₂ v) = A.auxDef_6224 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : AuxNs2652 y R) (hx : ∀ v, AuxNs2652 (x v) R)
    (h_step_19914 : h_step_6667.g (Fin.last k) = aux_sym_439 OnePoint.infty) (h_step_6136 : h_step_6667.z (Fin.last k) = y)
    (h_step_27389 : h_step_6667.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (aux_sym_4569 v).g (Fin.last k) = aux_sym_3825 ((v : ℕ) : ℤ)) (h_step_8231 : ∀ v, (aux_sym_4569 v).z (Fin.last k) = x v)
    (h_step_24145 : ∀ v, (aux_sym_4569 v).R (Fin.last k) = R)
    {δ : ℝ} (h_step_33282 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {aux_sym_2934 D₁ m₁ m₂ err : ℝ} (h_step_1806 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * aux_sym_2804 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_2934 + err)
    (hh : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_2934 - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * aux_sym_2934 + 2 * k * hi * m₁ - err ≤ aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2)
    (aux_sym_6589 : ∀ v, (k : ℝ) ^ 2 * aux_sym_2934 - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ aux_sym_2804 ((aux_sym_4569 v).aux_sym_228.aux_sym_347 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (h_step_16070 : aux_sym_2804 y ^ 2 ≤ err) (hxn : ∀ v, aux_sym_2804 (x v) ^ 2 ≤ err) (hδ : δ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ err) :
    ∑ v : ZMod P, aux_sym_83 P D.aux_sym_228 v q ≤ 300 * err := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_step_50089 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_step_9441 : (0 : ℝ) < hi := lt_of_lt_of_le h_step_50089 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have aux_sym_969 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) with h_step_7004
  have h_step_21100 : 0 ≤ aux_sym_2934 + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * aux_sym_2934 + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * aux_sym_2934 + err) / (k : ℝ) ^ 2 := div_nonneg this aux_sym_969.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * aux_sym_2934 + err) / (k : ℝ) ^ 2 := this
      _ = aux_sym_2934 + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, aux_sym_2804 (D.z w) ≤ Real.sqrt (aux_sym_2934 + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : aux_sym_2804 (D.z w) ^ 2 ≤ aux_sym_2934 + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc aux_sym_2804 (D.z w) ^ 2 = ((k : ℝ) ^ 2 * aux_sym_2804 (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * aux_sym_2934 + err) / (k : ℝ) ^ 2 := by gcongr
        _ = aux_sym_2934 + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (aux_sym_10020.aux_sym_6881 _)] at h3
  have aux_sym_4448 := aux_le_lem_446 D hζ hp
  rw [Real.sq_sqrt h_step_21100] at aux_sym_4448
  have h_step_13757 : D.aux_sym_228.aux_sym_92 ≤ ((k : ℝ) ^ 2 * aux_sym_2934 + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (aux_sym_2934 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * aux_sym_2934 + err := by field_simp
    rw [this] at aux_sym_4448
    exact aux_sym_4448
  have hci := aux_le_lem_9559 D h_step_6667 hgi hzi h_step_21673 hp
  rw [h_step_19914, h_step_6136, h_step_27389] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - D.aux_sym_228.aux_sym_92 := by
    nlinarith [hci, hinf, h_step_16070, h_step_13757]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.aux_sym_228.matrixDef_241 (aux_sym_3825 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have h_step_8070 := aux_le_lem_9559 D (aux_sym_4569 w) (h_step_13826 w) (aux_sym_6080 w) (h_step_37551 w) hp
    rw [hgl w, h_step_8231 w, h_step_24145 w] at h_step_8070
    nlinarith [h_step_8070, aux_sym_6589 w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_step_9441]
    linarith [hb]
  have key := zmod_sum_le_of_dist_lem_2 P D hlo hlh h_step_28292 F₂ hT hF hq x hy hx h_step_33282 hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_step_1806, mul_le_mul_of_nonneg_right h_step_28292 h_step_1806]
  calc ∑ v : ZMod P, aux_sym_83 P D.aux_sym_228 v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end aux_sym_10207.AuxNs124
