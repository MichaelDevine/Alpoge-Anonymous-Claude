import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

section WittSubspaceNs360

variable {F : Type} [Field F] [NumberField F] [Algebra F ArtinGaloisStruct462] {v : AbsoluteValue ArtinGaloisStruct462 ℝ} {l : FinitePlace F}

theorem WittSubspaceWeightNs2.val_iff_lem (h : WittSubspaceWeightNs2 v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem WittSubspaceWeightNs2.matrix_linear_le_lem_42 (h : WittSubspaceWeightNs2 v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.val_iff_lem a 1

theorem WittSubspaceWeightNs2.val_lt_of_irred_lem (h : WittSubspaceWeightNs2 v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.val_iff_lem 1 a).not

theorem WittSubspaceWeightNs2.witt_subspace_lt_lem_6 (h : WittSubspaceWeightNs2 v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.val_lt_of_irred_lem n).2 hn

theorem WittSubspaceWeightNs2.witt_subspace_eq_lem_4 (h : WittSubspaceWeightNs2 v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem abs_sum_le_lem_98 (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F ArtinGaloisStruct462]

theorem WittSubspaceNs14.fin_place_log_lt_lem (P : WittSubspaceNs14 F) (l : FinitePlace F) : 0 < val_iff_lem_8 l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem WittSubspaceNs14.nat_deg_exists_lem_2 (P : WittSubspaceNs14 F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem WittSubspaceNs14.core_arithmetic_eq_zero_lem_1046 (P : WittSubspaceNs14 F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.fin_place_log_lt_lem l))

theorem WittSubspaceNs14.convex_measure_lt_lem_2 (P : WittSubspaceNs14 F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem WittSubspaceNs14.fin_place_log_le_lem_2 (P : WittSubspaceNs14 F) (l : FinitePlace F) : P.matrix_linear_ne_zero_lem_412 l = -val_iff_lem_8 l - Real.log (l (P.p l)) := by
  rw [WittSubspaceNs14.matrix_linear_ne_zero_lem_412, map_div₀, Real.log_div (P.nat_deg_exists_lem_2 l).ne' (P.convex_measure_lt_lem_2 l).ne', P.size, Real.log_exp]

theorem WittSubspaceNs14.log_le_of_fin_place_lem_4 (P : WittSubspaceNs14 F) (l : FinitePlace F) : 0 ≤ P.matrix_linear_ne_zero_lem_412 l := by
  rw [WittSubspaceNs14.matrix_linear_ne_zero_lem_412, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.convex_measure_lt_lem_2 l)).2 (P.top l _ (P.lt l)))

end WittSubspaceNs360

section IsIdealFinrankExistsPred

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {β : Valuation ArtinGaloisStruct462 ℝ≥0} {x : K} {c : ArtinGaloisStruct462} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem witt_subspace_eq_lem_1552 (V : Val.CoreArithmeticNs134) (hρ : 0 < ρ) (h : ArtinGaloisNs88 β x c ρ μ) (a : ArtinGaloisStruct462) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly ArtinGaloisStruct462 β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra ArtinGaloisStruct462 K] in
theorem sum_le_lem_68 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra ArtinGaloisStruct462 K] in
theorem sum_lt_lem_160 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem witt_subspace_le_lem_272 (V : Val.CoreArithmeticNs134) [MatrixLinearNs232 ArtinGaloisStruct462 K] {X : Frame ArtinGaloisStruct462 K} {s : ℕ} {b : Fin s → ArtinGaloisStruct462} (hb : MatrixLinearNs118 X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, ArtinGaloisNs88 β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : mkPlacedTensor (matrix_linear_le_lem_4 β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [subsetLogPrice, matrix_linear_le_lem_4, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.val_fld_988 ArtinGaloisStruct462 K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem witt_subspace_le_lem_506 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → ArtinGaloisStruct462) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end IsIdealFinrankExistsPred

theorem witt_subspace_le_lem_868 {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) : 2 ≤ w := by
  simp only [convex_measure_le_of_zmod_lem, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end Arithmetic2.Parshin.WittSubspaceNs2
