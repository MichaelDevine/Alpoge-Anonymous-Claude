module
public import Proofs.Metric.DistNnrealFinsetEq14
public import Proofs.Finset.NnrealFinsetSumLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : aux_sym_3844.{0} 𝔽}

theorem dist_le_lem_372 (hM : M.aux_sym_127 = 1) {h : M.F} {aux_sym_5734 R₀ k : ℕ} (hk : 1 ≤ k) (hh : AuxNs2652 h aux_sym_5734)
    (h_step_10213 : aux_sym_5734 ≤ k * R₀) : dist (aux_decl_664 (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact hM
  have aux_sym_6142 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_step_22889 : (aux_sym_5734 : ℝ) ≤ k * R₀ := by exact_mod_cast h_step_10213
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_23054 : ((k : ℝ≥0)⁻¹ • h).aux_decl_133 ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply aux_sym_6440.ext
    funext a
    rw [aux_sym_6440.aux_sym_7525]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [aux_sym_6440.aux_sym_10291 aux_sym_6142]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h_step_48525 := h1; push_cast at h_step_48525; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold aux_decl_664
  rw [h_step_23054, dist_comm]
  refine (aux_sym_6440.dist_le_lem_299 one_pos _).trans ?_
  rw [hm]
  simp

theorem aux_eq_lem_10444 (hM : M.aux_sym_127 = 1) {k : ℕ} (D : AuxStruct29 M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p).aux_sym_2728 = aux_sym_2804 (D.aux_sym_228.aux_sym_347 p').aux_sym_2728 := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact hM
  have h1 := aux_sym_6440.aux_eq_lem_10909 hm (D.aux_sym_228.aux_sym_347 p)
  have h2 := aux_sym_6440.aux_eq_lem_10909 hm (D.aux_sym_228.aux_sym_347 p')
  rw [D.aux_sym_228.aux_eq_lem_11738 hp, D.sum_eq_lem_765 hp] at h1
  rw [D.aux_sym_228.aux_eq_lem_11738 hp', D.sum_eq_lem_765 hp'] at h2
  exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 (h1.trans h2.symm)

theorem aux_le_lem_7025 (hM : M.aux_sym_127 = 1) {k : ℕ} (D : AuxStruct29 M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 p).aux_sym_2728 ≤ D.aux_sym_5734 :=
  aux_le_lem_10559 hM (D.aux_lem_3719 hp)

theorem aux_le_lem_4562 {k : ℕ} (D : AuxStruct29 M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.aux_sym_5734 ≤ k * R₀ := by
  unfold AuxStruct29.aux_sym_5734
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end aux_sym_9833.Field
