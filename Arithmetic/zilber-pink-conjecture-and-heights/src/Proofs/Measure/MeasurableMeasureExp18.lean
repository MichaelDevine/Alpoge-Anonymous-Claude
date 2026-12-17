module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureZmodDistLe71
public import Proofs.Measure.MeasureZmodDistLe75
public import Proofs.Metric.ZmodDistLogEq8
public import Proofs.Finset.ExpNnrealFinsetLt4
public import Proofs.Measure.MeasureExpNnreal4
public import Proofs.Measure.MeasureExpLogLe23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

private theorem aux_lem_710 {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : AuxNs5949 n (aux_sym_55 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold aux_sym_55; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold aux_sym_55; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold aux_sym_55
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold aux_sym_55; funext μ; simp [show ¬ m < j by omega]

theorem aux_lem_23585 (h : expLogDef_2) : expNnrealDef_4 := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg aux_sym_4153 hq h_step_38262
  have h_step_48542 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, h_step_5984, h_step_29166⟩ := sc.aux_le_lem_7825
  have J : ∀ p : Fin g.K × Fin sc.n, w.AuxStruct96 sc.ω q sc.n (aux_sym_55 (p.2 + 1) (g.aux_sym_2084 p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (nonempty_of_exp_log_lem_2 hC (c₁ + 3) _ (by omega) h_step_48542 w sc g hW q hq h_step_38262 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with h_step_47152
  set R₀ := X ^ C with h_step_12208
  set aux_sym_3296 := sc.T ^ c₁ with h_step_41557
  have hX : aux_sym_3296 * sc.T ^ 3 = X := by rw [h_step_41557, h_step_47152, pow_add]
  have h_step_13241 : 1 ≤ aux_sym_3296 := one_le_pow₀ aux_sym_9572
  have hX1 : 1 ≤ X := one_le_pow₀ aux_sym_9572
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858⟩ := log_le_lem_334 hT hX h_step_13241 hR h_step_10953 hK0 hK aux_sym_1930 h_step_29166
  have h_step_17555 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [h_step_12208, h_step_47152, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have h_step_45884 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) _
  have h_step_54648 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by omega)) (by positivity)
  have h_step_40652 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have h_step_16341 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 aux_sym_1930)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have h_step_12023 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have h_step_54353 : 0 < X := by positivity
  have h_step_46413 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have h_step_46660 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (aux_sym_3296⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [h_step_16341]
    refine le_trans (aux_le_lem_9391 hT hX h_step_13241 hR h_step_10953 hN1 hN2 (by positivity) h_step_12023 ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans h_step_54648 (le_trans h_step_40652 hΛ))
      rw [h_step_17555]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := AuxNs1686.log_sum_eq_of_nnreal_lem w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => aux_sym_55 ((p.2 : ℕ) + 1) (g.aux_sym_2084 p.1)) cf J (inv_pos.2 h_step_54353).le
    (fun p _ => aux_lem_710 p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (aux_sym_4153 _ _)) hR
    (by positivity) (inv_pos.2 h_step_54353) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl h_step_46660
  have h_step_55675 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * aux_sym_55 ((p.2 : ℕ) + 1) (g.aux_sym_2084 p.1) m μ) = a := by
    funext m μ
    rw [hg.exp_finset_eq_of_nnreal_lem ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := h_step_55675 ▸ J₁
  have h_step_15949 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ h_step_45884
    rw [h_step_17555]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have h_step_52148 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (aux_sym_3296 ^ 4 * sc.T ^ 4)⁻¹ := by rw [h_step_41557, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ aux_sym_2439, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.aux_sym_7862 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul h_step_43370 h_step_15949 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_7542 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.aux_sym_7862 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl aux_sym_1930) sc.log_fld_46
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [h_step_47152, ← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨aux_sym_1169, -⟩ := AuxNs1686.AuxStruct96.aux_sym_1710 w J₂ ha aux_sym_4153 hτ1 hτ2 hq' hh
  have hk := aux_le_lem_906 hT h_step_13241
  rw [← h_step_52148] at hk
  rw [h_step_16341] at aux_sym_1169
  refine Exists.elim (AuxNs1686.AuxStruct96.mono w aux_sym_1169 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun h_step_46547 _ => ⟨h_step_46547⟩
  · refine le_trans s1 ?_
    rw [h_step_17555]
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg aux_sym_4786 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [h_step_17555]
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.fld_2271.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have h_step_2433 : 0 ≤ R₀ ^ 2 := by positivity
    have h_step_54353 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg aux_sym_4786 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 h_step_2433 hA) h3 h_step_54353 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem nnreal_le_lem_34 (h : expNnrealDef_4) : ∃ c : ℕ, ∀ (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → aux_sym_4585 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], AuxNs5949 sc.n a → g.AuxNs4445 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AuxNs3805 sc q a) :=
  nnreal_le_lem_23 h

end aux_sym_9833
