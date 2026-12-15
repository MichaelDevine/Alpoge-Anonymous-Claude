import Proofs.WittSubspace.FixedDegreeSubmoduleStruct84

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace MatrixLinearNs532

theorem sum_eq_lem_1752 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : CombinatoricsGraphNs4 dep) :
    ∑ l, absDef_436 p b l = Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) b := by
  simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem matrix_linear_le_lem_290 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : CombinatoricsGraphNs4 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have core_arithmetic_eq_lem_15176 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sum_prod_mem_of_mvpoly_poly_lem_2 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have deriv_coeff_nat_deg_le_lem_6 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact hmul _ _ _ _ (deriv_coeff_nat_deg_le_lem_6 v (b v)) ih

end MatrixLinearNs532

open MatrixLinearNs532 in
theorem matrix_linear_eq_lem_1298 : MatrixLinearNs532 := by
  intro val_fld_5846 h_ne_zero_hyp_538 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_ne_zero_hyp_538 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := val_fld_5846 p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_step_hyp_23802 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, core_arithmetic_eq_lem_15176, hi, hk⟩ := h_step_hyp_23802
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero core_arithmetic_eq_lem_15176 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176]
    simp [hz]
  push Not at h_step_hyp_23802
  obtain ⟨artin_galois_le_lem_3434, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have witt_subspace_eq_zero_lem_174 : ∀ i k, i ∉ A → k ∈ A → absDef_436 p b (i, k) = 0 := by
    intro i k hi hk
    simp only [absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_step_hyp_23802 v core_arithmetic_eq_lem_15176 (h ▸ hi))
    · simp
  have h_step_hyp_44912 : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_eq_lem_1752, ← sum_eq_lem_1752, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_step_hyp_44304 := matrix_linear_le_lem_290 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, absDef_436 p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, absDef_436 p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← artin_galois_le_lem_3434 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => witt_subspace_eq_zero_lem_174 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, absDef_436 p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, absDef_436 p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_2 (wittSubmoduleWittDef_2 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ mvpoly_poly_tot_deg_le_lem_206
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) / p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤ θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end Arithmetic2.FixedDegree
