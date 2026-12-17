import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

section AuxNs2209

variable {F : Type} [Field F] [NumberField F] [Algebra F aux_sym_7787] {v : AbsoluteValue aux_sym_7787 ℝ} {l : FinitePlace F}

theorem AuxNs4698.aux_sym_85 (h : AuxNs4698 v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem AuxNs4698.aux_lem_507 (h : AuxNs4698 v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.aux_sym_85 a 1

theorem AuxNs4698.aux_lem_166 (h : AuxNs4698 v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.aux_sym_85 1 a).not

theorem AuxNs4698.aux_lt_lem_25 (h : AuxNs4698 v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.aux_lem_166 n).2 hn

theorem AuxNs4698.aux_eq_lem_14 (h : AuxNs4698 v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem aux_le_lem_4886 (aux_sym_6589 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := aux_sym_6589.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F aux_sym_7787]

theorem AuxNs72.aux_lem_9971 (P : AuxNs72 F) (l : FinitePlace F) : 0 < aux_sym_225 l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem AuxNs72.aux_sym_233 (P : AuxNs72 F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem AuxNs72.aux_lem_32747 (P : AuxNs72 F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.aux_lem_9971 l))

theorem AuxNs72.aux_lt_lem_18 (P : AuxNs72 F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem AuxNs72.aux_eq_lem_11458 (P : AuxNs72 F) (l : FinitePlace F) : P.aux_sym_5212 l = -aux_sym_225 l - Real.log (l (P.p l)) := by
  rw [AuxNs72.aux_sym_5212, map_div₀, Real.log_div (P.aux_sym_233 l).ne' (P.aux_lt_lem_18 l).ne', P.size, Real.log_exp]

theorem AuxNs72.le_of_place_lem_34 (P : AuxNs72 F) (l : FinitePlace F) : 0 ≤ P.aux_sym_5212 l := by
  rw [AuxNs72.aux_sym_5212, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.aux_lt_lem_18 l)).2 (P.top l _ (P.lt l)))

end AuxNs2209

section subalgebra_aux

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] {β : Valuation aux_sym_7787 ℝ≥0} {x : K} {c : aux_sym_7787} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem aux_eq_lem_7265 (V : Val.AuxNs263) (hρ : 0 < ρ) (h : AuxNs444 β x c ρ μ) (a : aux_sym_7787) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly aux_sym_7787 β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra aux_sym_7787 K] in
theorem sum_le_of_finset_lem_6 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra aux_sym_7787 K] in
theorem sum_lt_of_finset_lem_12 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem aux_le_lem_2278 (V : Val.AuxNs263) [AuxNs699 aux_sym_7787 K] {X : Frame aux_sym_7787 K} {s : ℕ} {b : Fin s → aux_sym_7787} (hb : AuxNs364 X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, AuxNs444 β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : aux_sym_5630 (aux_decl_53 β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [aux_sym_7356, aux_decl_53, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.aux_sym_1900 aux_sym_7787 K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem i_sup_le_lem_10 (v : AbsoluteValue aux_sym_7787 ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → aux_sym_7787) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end subalgebra_aux

theorem aux_lem_21222 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ aux_decl_303 n₀ n₁) : 2 ≤ w := by
  simp only [aux_decl_303, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end aux_sym_5167.AuxNs6225.AuxNs9
