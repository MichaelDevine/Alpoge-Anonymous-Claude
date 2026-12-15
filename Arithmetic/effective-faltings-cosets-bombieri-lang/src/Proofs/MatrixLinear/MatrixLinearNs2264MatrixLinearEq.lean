module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264

namespace MatrixLinearNs2264

theorem matrix_linear_eq_zero_of_submodule_lem_48 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

theorem sum_exists_lem_232 {K L : Type} [Field K] [CharZero K] [Field L] (ι : K →+* L) (wronskian : MatrixLinearNs58)
    {r : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (v : Fin r → Derivation ℚ K K) (x : τ → K)
    (hx : IsSumEqZeroPred26 v x) (y : τ → L) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), ∑ b, y b * ι (abs_sum_exists_of_deg_lem (v ∘ a) (x b)) ≠ 0 := by
  obtain ⟨m, a, diff_det_eq_of_matrix_lem_6⟩ := wronskian K r τ v x hx
  set M : Matrix τ τ K := Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ a b) (x l) with h_step_hyp_22732
  have hM : (ι.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero ι).mpr diff_det_eq_of_matrix_lem_6
  have coeff_ne_zero_of_val_lem : Matrix.mulVec (ι.mapMatrix M) y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero hM
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  refine ⟨m b, a b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, h_step_hyp_22732, Matrix.of_apply,
    Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end MatrixLinearNs2264

theorem core_arithmetic_eq_lem_5672 : IsMatrixLinearEqPred1478 := by
  intro commuting span wronskian independent small order 𝒮 X Φ r v lam val_fld_4140 hΦ core_arithmetic_eq_lem_15176 h_step_hyp_61588
  by_contra hno
  obtain ⟨v', h_supp_mem_hyp_54, h_mem_hyp_2074, hcomm⟩ := commuting 𝒮 X r v core_arithmetic_eq_lem_15176
  have h_subset_hyp_50 : ∀ Φ', X.CombinatoricsGraphNs372 Φ' → Φ ⊆ Φ' → X.IsMatrixDetExistsPred60 Φ' v' (-lam) :=
    fun Φ' h₁ h₂ => span 𝒮 X Φ' r v v' (-lam) core_arithmetic_eq_lem_15176.1 h_mem_hyp_2074 (h_step_hyp_61588 Φ' h₁ h₂)
  have h_val_hyp_210 : ¬ X.IsMatrixLinearExistsPred284 v' := by
    rintro ⟨b, t, hb, ht, h_step_hyp_14332⟩
    refine hno ⟨b, t, hb, ht, fun a k => ?_⟩
    refine MatrixLinearNs2264.matrix_linear_eq_zero_of_submodule_lem_48 (s := Set.range v') ?_ ?_
    · rintro d ⟨c, rfl⟩
      exact h_step_hyp_14332 c k
    · rw [h_mem_hyp_2074]
      exact Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨t, matrix_linear_exists_lem_1318, hind⟩ := independent 𝒮 X r v' h_supp_mem_hyp_54 h_val_hyp_210
  obtain ⟨H, hH⟩ := order 𝒮 X (r + 1) t matrix_linear_exists_lem_1318
  obtain ⟨k, y, hy0, h_step_hyp_61596, h_mem_hyp_1406⟩ := small 𝒮 X r v' t (⌈H / lam⌉₊ + 1) h_supp_mem_hyp_54 hcomm
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hy0 (funext fun b => (b 0).elim0))
  classical
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.ι (abs_sum_exists_of_deg_lem (v' ∘ a) (power_2 t b)) ≠ 0 :=
    MatrixLinearNs2264.sum_exists_lem_232 X.ι wronskian v' (power_2 t) (hind k) y hy0
  have hm : (Nat.find hex : ℝ) * lam ≤ k * H := hH Φ r k (Nat.find hex) v' lam y hΦ h_supp_mem_hyp_54 h_subset_hyp_50 h_step_hyp_61596
    (fun j hj a => by
      by_contra h
      exact Nat.find_min hex hj ⟨a, h⟩)
    (Nat.find_spec hex)
  have h_step_hyp_5882 : (⌈H / lam⌉₊ + 1) * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_mem_hyp_1406 _ (not_le.mp h) a)
  have h_step_hyp_14108 : ((⌈H / lam⌉₊ : ℝ) + 1) * k ≤ Nat.find hex := by exact_mod_cast h_step_hyp_5882
  have hA : H < ((⌈H / lam⌉₊ : ℝ) + 1) * lam := by
    have h := Nat.le_ceil (H / lam)
    rw [div_le_iff₀ val_fld_4140] at h
    nlinarith
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_14108 val_fld_4140.le, mul_lt_mul_of_pos_left hA h_le_hyp_14672]

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
