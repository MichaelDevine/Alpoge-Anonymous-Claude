import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs1068

open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)

theorem matrix_linear_le_lem_1068 {x a : ℝ≥0} {S : Set ℝ≥0} (hS : S.Nonempty) (h : ∀ s ∈ S, x ≤ a * s) :
    x ≤ a * sInf S := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨s, hs⟩ := hS
    simpa using h s hs
  · have ha' : 0 < a := pos_iff_ne_zero.mpr ha
    rw [mul_comm, ← div_le_iff₀ ha']
    exact le_csInf hS fun s hs => (div_le_iff₀ ha').mpr (by rw [mul_comm]; exact h s hs)

theorem abs_sum_exists_of_submodule_lem {A : Set V} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω A) :
    {s | ∃ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V), (∀ i, q i ∈ A) ∧ (∀ i, b (c i) ≤ s) ∧
      v = ∑ i, c i • q i}.Nonempty := by
  obtain ⟨n, c, q, h⟩ := Submodule.mem_span_set'.mp core_arithmetic_eq_lem_15176
  exact ⟨Finset.univ.sup fun i => b (c i), n, c, fun i => q i, fun i => (q i).2,
    fun i => Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i), h.symm⟩

theorem log_le_lem_6 {A : Set V} {v : V} {s : ℝ≥0} {n : ℕ} (c : Fin n → Ω) (q : Fin n → V)
    (hq : ∀ i, q i ∈ A) (hc : ∀ i, b (c i) ≤ s) (core_arithmetic_eq_lem_15176 : v = ∑ i, c i • q i) : expDef_2 b A v ≤ s :=
  csInf_le (OrderBot.bddBelow _) ⟨n, c, q, hq, hc, core_arithmetic_eq_lem_15176⟩

theorem matrix_linear_le_of_submodule_sum_lem_2 {A : Set V} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span Ω A) {x a : ℝ≥0}
    (h : ∀ (n : ℕ) (c : Fin n → Ω) (q : Fin n → V) (s : ℝ≥0), (∀ i, q i ∈ A) → (∀ i, b (c i) ≤ s) →
      v = ∑ i, c i • q i → x ≤ a * s) :
    x ≤ a * expDef_2 b A v :=
  matrix_linear_le_lem_1068 (abs_sum_exists_of_submodule_lem b core_arithmetic_eq_lem_15176) fun _ ⟨n, c, q, hq, hc, hs⟩ => h n c q _ hq hc hs

theorem log_card_sum_le_lem_2 {r : ℕ} {e : Fin r → V} {ν : V → ℝ≥0} (h : MatrixLinearNs1310 b ν e) {n : ℕ} (c : Fin n → Ω)
    (w : Fin n → V) (hw : ∀ i, w i ∈ Submodule.span Ω (Set.range e)) {s s' : ℝ≥0}
    (hc : ∀ i, b (c i) ≤ s') (hν : ∀ i, ν (w i) ≤ s) : ν (∑ i, c i • w i) ≤ s' * s := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [h.core_arithmetic_eq_zero_lem_6]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hmem : ∑ j ∈ t, c j • w j ∈ Submodule.span Ω (Set.range e) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hw j)
    refine (h.log_le_lem_14 (Submodule.smul_mem _ _ (hw i)) hmem).trans (max_le ?_ ih)
    rw [h.smul _ (hw i)]
    exact mul_le_mul' (hc i) (hν i)

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs1068

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open scoped NNReal
open MatrixLinearNs1068

theorem ArtinGaloisNs690 : IsArtinGaloisEqPred652 := by
  intro Ω V V' V'' _ _ _ _ _ _ _ b A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ν W' f s h_step_hyp_31524 hA v core_arithmetic_eq_lem_15176
    obtain ⟨r, e, rfl, h_step_hyp_2712⟩ := h_step_hyp_31524
    refine matrix_linear_le_of_submodule_sum_lem_2 b core_arithmetic_eq_lem_15176 fun n c q s' hq hc hrep => ?_
    subst hrep
    simp only [map_sum, map_smul]
    rw [mul_comm]
    exact log_card_sum_le_lem_2 b h_step_hyp_2712 c (fun i => f (q i)) (fun i => (hA _ (hq i)).1) hc fun i => (hA _ (hq i)).2
  · intro r e hli h_step_hyp_44916 h_step_hyp_46074 a
    choose d hd h_diff_hyp_96 using h_step_hyp_46074
    apply le_antisymm
    · exact log_le_lem_6 b a e h_step_hyp_44916 (fun i => Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)) rfl
    · have h_mem_hyp_2074 : ∑ i, a i • e i ∈ Submodule.span Ω A :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_step_hyp_44916 i))
      refine (matrix_linear_le_of_submodule_sum_lem_2 b h_mem_hyp_2074 (a := 1) fun n c q s hq hc hrep => ?_).trans_eq (one_mul _)
      rw [one_mul]
      refine Finset.sup_le fun i _ => ?_
      have hx : ∑ i, (∑ j, c j * d (q j) (hq j) i) • e i = ∑ j, c j • q j := by
        conv_rhs => rw [Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (h_diff_hyp_96 (q j) (hq j))]
        simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
        exact Finset.sum_comm
      have h0 := Fintype.linearIndependent_iff.mp hli (fun i => a i - ∑ j, c j * d (q j) (hq j) i)
        (by simp only [sub_smul, Finset.sum_sub_distrib, hx, hrep, sub_self]) i
      rw [sub_eq_zero.mp h0]
      refine Valuation.map_sum_le b fun j _ => ?_
      rw [map_mul, ← mul_one s]
      exact mul_le_mul' (hc j) (hd (q j) (hq j) i)
  · intro A₁ hA₁ v core_arithmetic_eq_lem_15176
    refine csInf_le_csInf (OrderBot.bddBelow _) (abs_sum_exists_of_submodule_lem b core_arithmetic_eq_lem_15176) ?_
    rintro s ⟨n, c, q, hq, hc, h⟩
    exact ⟨n, c, q, fun i => hA₁ (hq i), hc, h⟩
  · intro A' A'' f hf v core_arithmetic_eq_lem_15176 v' hv'
    rw [mul_comm]
    refine matrix_linear_le_of_submodule_sum_lem_2 b core_arithmetic_eq_lem_15176 fun n c q s hq hc hrep => ?_
    rw [mul_comm]
    refine matrix_linear_le_of_submodule_sum_lem_2 b hv' fun m c' q' s' hq' hc' h_eq_hyp_5202 => ?_
    subst hrep h_eq_hyp_5202
    have hsum : f (∑ i, c i • q i) (∑ j, c' j • q' j) =
        ∑ p : Fin n × Fin m, (c p.1 * c' p.2) • f (q p.1) (q' p.2) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        mul_smul, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    refine log_le_lem_6 b (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => f (q (finProdFinEquiv.symm k).1) (q' (finProdFinEquiv.symm k).2))
      (fun k => hf _ (hq _) _ (hq' _)) (fun k => ?_) ?_
    · rw [map_mul]
      exact mul_le_mul' (hc _) (hc' _)
    · rw [hsum]
      exact (Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin n × Fin m => (c p.1 * c' p.2) • f (q p.1) (q' p.2))).symm

end Arithmetic2.CoreArithmeticNs3662.Pair
