import Proofs.WittVector.WittMvpolyMatrix5

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

namespace AuxNs1417

theorem sum_eq_lem_609 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : aux_sym_87 dep) :
    ∑ l, aux_sym_8248 p b l = Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) b := by
  simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem finsupp_le_lem_5 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : aux_sym_87 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : aux_sym_384 (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have aux_sym_6589 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sum_prod_mem_lem {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have aux_sym_5406 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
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
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact hmul _ _ _ _ (aux_sym_5406 v (b v)) ih

end AuxNs1417

open AuxNs1417 in
theorem aux_decl_500 : AuxNs1417 := by
  intro aux_sym_9614 h_step_15425 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_step_15425 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := aux_sym_9614 p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : aux_sym_384 (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have aux_sym_398 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [aux_sym_398, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases h_step_21078 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, aux_sym_6589, hi, hk⟩ := h_step_21078
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero aux_sym_6589 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp aux_sym_6589]
    simp [hz]
  push Not at h_step_21078
  obtain ⟨aux_sym_10077, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have aux_sym_6647 : ∀ i k, i ∉ A → k ∈ A → aux_sym_8248 p b (i, k) = 0 := by
    intro i k hi hk
    simp only [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (h_step_21078 v aux_sym_6589 (h ▸ hi))
    · simp
  have h_step_39649 : Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : aux_sym_384 (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_eq_lem_609, ← sum_eq_lem_609, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_step_39144 := finsupp_le_lem_5 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, aux_sym_8248 p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, aux_sym_8248 p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← aux_sym_10077 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => aux_sym_6647 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, aux_sym_8248 p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, aux_sym_8248 p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have aux_sym_8200 := sum_prod_mem_lem (submoduleDef_114 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ aux_sym_8200
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) / p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤ θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight (fun v : aux_sym_384 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end aux_sym_5167.AuxNs1036
