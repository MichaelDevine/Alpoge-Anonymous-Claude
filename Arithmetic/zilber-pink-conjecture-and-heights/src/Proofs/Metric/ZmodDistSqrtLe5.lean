module

public import Proofs.Metric.ZmodDistNnrealLe6
public import Proofs.Matrix.MatrixDetDistLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem le_of_zmod_dist_lem_9 {k : ℕ} (hk : 1 ≤ k) (D : aux_sym_10033.AuxStruct29 A.M k) (h_step_6667 : aux_sym_10033.AuxStruct29 A.M (k + 1)) (aux_sym_4569 : ZMod P → aux_sym_10033.AuxStruct29 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_6667.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_6667.z w.castSucc = D.z w)
    (h_step_21673 : ∀ w : Fin k, h_step_6667.R w.castSucc = D.R w)
    (h_step_13826 : ∀ v (w : Fin k), (aux_sym_4569 v).g w.castSucc = D.g w) (aux_sym_6080 : ∀ v (w : Fin k), (aux_sym_4569 v).z w.castSucc = D.z w)
    (h_step_37551 : ∀ v (w : Fin k), (aux_sym_4569 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (h_step_37396 : θ ≤ 1)
    (h_step_28292 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_step_15948 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.auxDef_6224 P T₀ ⊞₂ A.auxDef_6224 P h_step_15948 = 0)
    (hF : ∀ v, A.auxDef_6224 P F₁ ⊞₂ A.auxDef_6224 P (F₂ v) = A.auxDef_6224 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : AuxNs2652 y R) (hx : ∀ v, AuxNs2652 (x v) R)
    (h_step_19914 : h_step_6667.g (Fin.last k) = aux_sym_439 OnePoint.infty) (h_step_6136 : h_step_6667.z (Fin.last k) = y)
    (h_step_27389 : h_step_6667.R (Fin.last k) = R)
    (hgl : ∀ v, (aux_sym_4569 v).g (Fin.last k) = aux_sym_3825 (u v)) (h_step_8231 : ∀ v, (aux_sym_4569 v).z (Fin.last k) = x v)
    (h_step_24145 : ∀ v, (aux_sym_4569 v).R (Fin.last k) = R)
    {δ : ℝ} (h_step_33282 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {aux_sym_2934 D₁ m₁ m₂ err : ℝ} (h_step_1806 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * aux_sym_2804 (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_2934 + err)
    (hh : (k : ℝ) ^ 2 * aux_sym_2934 - 2 * k * D₁ - err ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2)
    (aux_sym_6589 : ∀ v, 2 * k * lo * m₂ - err ≤ aux_sym_2804 ((aux_sym_4569 v).aux_sym_228.aux_sym_347 (0, 1)) ^ 2 - aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (h_step_16070 : aux_sym_2804 y ^ 2 ≤ err) (hxn : ∀ v, aux_sym_2804 (x v) ^ 2 ≤ err) (hδ : δ * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ err)
    (v : ZMod P) :
    aux_sym_83 P D.aux_sym_228 v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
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
  have h_step_13757 : D.aux_sym_228.aux_sym_92 ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (aux_sym_2934 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * aux_sym_2934 + err := by field_simp
    rw [this] at aux_sym_4448
    nlinarith [hh]
  have hci := aux_le_lem_9559 D h_step_6667 hgi hzi h_step_21673 hp
  rw [h_step_19914, h_step_6136, h_step_27389] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y R - D.aux_sym_228.aux_sym_92 := by
    nlinarith [hci, hinf, h_step_16070, h_step_13757]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.aux_sym_228.matrixDef_241 (aux_sym_3825 (u w)) (x w) R := by
    intro w
    have h_step_8070 := aux_le_lem_9559 D (aux_sym_4569 w) (h_step_13826 w) (aux_sym_6080 w) (h_step_37551 w) hp
    rw [hgl w, h_step_8231 w, h_step_24145 w] at h_step_8070
    nlinarith [h_step_8070, aux_sym_6589 w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_step_9441]
    linarith [hb]
  have key := aux_lem_9884 P D hlo hlh hθ h_step_37396 h_step_28292 F₂ u hu hT hF hq x hy hx h_step_33282 hxd h₁ h₂ hb' le_rfl v
  have h_step_23956 : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_step_1806]
  calc aux_sym_83 P D.aux_sym_228 v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ h_step_23956
      exact max_le ho (by positivity)

end aux_sym_9833
