import Proofs.MvPolynomial.MvpolySubmodulePrime12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_5167.AuxNs477 (auxDef_10147 aux_decl_644 auxDef_13068)

namespace AuxNs3159

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev auxDef_8091 (r m : ℕ) (y : AuxNs4792 r) : aux_sym_384 (auxDef_994 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_131 (y : AuxNs4792 r) (N : ℕ) :
    aux_sym_2528 p (auxDef_994 r m) K (X y ^ N) = monomial (Finsupp.single (auxDef_8091 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [aux_sym_2528, aux_sym_3790, auxDef_994, auxDef_8091, ← pow_mul]

private theorem finsupp_eq_lem_38 (y : AuxNs4792 r) (N : ℕ) (ω : AuxNs4792 r → ℝ) :
    aux_sym_377 p ω (Finsupp.single (auxDef_8091 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]
  simp only [aux_sym_3308, auxDef_994]
  push_cast
  field_simp
  ring

private theorem aux_mem_lem_1425 (y : AuxNs4792 r) (N : ℕ) {ω : AuxNs4792 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    aux_sym_2528 p (auxDef_994 r m) K (X y ^ N) ∈ submoduleDef_45 p (auxDef_994 r m) K ω γ := by
  rw [finsupp_eq_lem_131]
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_eq_lem_38]
  exact h

private theorem aux_le_lem_7836 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    auxDef_10147 q s l m + κ ≤ aux_decl_644 1 q r s l m κ := by
  unfold aux_decl_644
  have h_step_45546 : 0 < r ^ 4 := by positivity
  have hst : auxDef_10147 q s l m + κ ≤ aux_sym_5167.AuxNs477.auxDef_4798 1 q s l m κ (1 + 1) := by
    simp only [aux_sym_5167.AuxNs477.auxDef_4798, aux_sym_5167.AuxNs477.auxDef_9390]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_step_45546
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end AuxNs3159

open AuxNs3159 in
theorem aux_lem_5730 : AuxNs3159 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : auxDef_10147 q s l m + δ ≤ auxDef_10147 q s l m + κ := by omega
  have hS := aux_le_lem_7836 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨aux_mem_lem_1425 _ _ ?_, aux_mem_lem_1425 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ AuxNs4792.aux_sym_1845 ≤ aux_sym_5167.AuxNs477.auxDef_3049 q r (τ ∘ auxDef_8719 r) := le_max_left _ _
    have h0 : 0 ≤ τ AuxNs4792.aux_sym_1845 := hτ _
    have hN' : ((auxDef_10147 q s l m + δ : ℕ) : ℝ) ≤ (auxDef_10147 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [auxDef_13068, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
