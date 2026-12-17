import Proofs.Valuation.ValuationSubmoduleNnrealDefs

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2967

open aux_sym_5167.AuxNs6291
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem aux_eq_lem_1415 {N : AuxNs345 L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem sum_eq_lem_230 {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem finset_eq_of_nnreal_lem_14 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem aux_lem_4568 (N : AuxNs345 L t) (b : aux_sym_3292 L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : AuxNs4580 b.1 μ (Submodule.span Ω (Set.range e)))
    (h_step_6270 : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.AuxNs3684 γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (aux_sym_3753 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.AuxNs3684 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.aux_eq_zero_lem_15]
  | succ k ih =>
    intro hk
    obtain ⟨g, h_step_26496, hg0, hgne, h_step_46016⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have h_step_39866 : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h_step_39866 _)
    have h_step_34530 : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set aux_sym_2730 : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single aux_sym_2730 1
    have h_step_13302 : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = aux_sym_2730
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => sum_eq_lem_230 e g p a
    obtain ⟨u, hu, hbu⟩ := h_step_6270 U hUW _ (h_step_39866 p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have h_step_21006 : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (h_step_39866 p) (hUW (h_step_34530 a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz aux_sym_2730
      simp [p, hg0 _ aux_sym_2730 le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, h_step_27897, h_step_1670, h_step_5757, h_step_48882⟩ := happ (Finset.univ.image a0)
    have h_step_5621 : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h_step_19220 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h_step_1670 a ha)
    have h_step_26148 : ∀ m : ℕ, b.AuxNs3684 (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact h_step_27897 a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (h_step_26148 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, aux_eq_lem_1415 _ (h_step_13302 j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aux_eq_lem_1415 _ (h_step_26496 i j)]
    have aux_sym_1930 : (n : Ω) ≠ 0 := by
      intro h
      have h1 := aux_sym_3753 n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set h_step_45946 : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have h_step_48254 : ∀ i, h_step_45946 i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => h_step_19220 m _ (h_step_5621 i))
    have h_step_41624 : ∀ i, γ (h_step_45946 i) = h_step_45946 i := by
      intro i
      simp only [h_step_45946, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, h_step_5757 _ (h_step_5621 i)] at e1 e2
      linear_combination e2 - e1
    have h_step_21651 : μ (∑ j, p j • e j - ∑ i, h_step_45946 i • x i) ≤ d := by
      have aux_sym_5944 : ∀ j, p j - ∑ i, h_step_45946 i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ aux_sym_1930, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [h_step_45946, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, h_step_45946 i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, aux_sym_5944, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (h_step_39866 p) (hUW (h_step_34530 _))),
        map_inv₀, aux_sym_3753 n hn.ne', inv_one, one_mul]
      refine (hU.aux_lem_504 _ _ fun m => W.sub_mem (h_step_39866 p) (hUW (h_step_34530 _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have h_step_49640 : 0 < ε := div_pos h_step_21006 (by positivity)
    choose a' h_step_7382 h_step_31763 using fun i => h_step_48882 (h_step_45946 i) (h_step_48254 i) (h_step_41624 i) ε h_step_49640
    set aux_sym_10007 : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have h_step_55268 : ∀ j, aux_sym_10007 j ∈ N.1 := fun j =>
      sub_mem (h_step_13302 j) (sum_mem fun i _ => mul_mem (h_step_7382 i) (h_step_26496 i j))
    have h_step_39688 : ∀ j : Fin r, k + 1 ≤ j.1 → aux_sym_10007 j = 0 := by
      intro j hj
      have hjk : j ≠ aux_sym_2730 := fun h => by rw [h] at hj; simp [aux_sym_2730] at hj
      simp [aux_sym_10007, p, hjk, fun i => hg0 i j (by omega)]
    set aux_sym_1504 := ∑ j, aux_sym_10007 j • e j
    have h_step_17285 : aux_sym_1504 = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have h_step_23363 : aux_sym_1504 ∈ W := h_step_39866 aux_sym_10007
    have h_step_31106 : ∀ u ∈ U, d ≤ μ (aux_sym_1504 + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (h_step_34530 _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = aux_sym_1504 + ∑ i, c i • x i := by
        rw [h_step_17285]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have h_step_31941 : μ aux_sym_1504 ≤ d := by
      have h1 : aux_sym_1504 = (∑ j, p j • e j - ∑ i, h_step_45946 i • x i) + ∑ i, (h_step_45946 i - a' i) • x i := by
        rw [h_step_17285]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (h_step_39866 p) (hUW (h_step_34530 _))) _ (hUW (h_step_34530 _))).trans (max_le h_step_21651 ?_)
      rw [h_step_46016]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (h_step_45946 i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (h_step_31763 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have h_step_9165 : ∀ u ∈ U, μ aux_sym_1504 ≤ μ (aux_sym_1504 + u) := fun u hu => h_step_31941.trans (h_step_31106 u hu)
    have h_step_51598 : aux_sym_1504 ≠ 0 := by
      intro h0
      have h1 := h_step_31106 0 U.zero_mem
      rw [h0, add_zero, hU.aux_eq_zero_lem_15] at h1
      exact (not_le.mpr h_step_21006) h1
    refine ⟨Fin.snoc g aux_sym_10007, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_step_55268 j
      · simpa using h_step_26496 i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_step_39688 j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_step_51598
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, finset_eq_of_nnreal_lem_14]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h_step_46016 fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • aux_sym_1504) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ aux_sym_1504)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • aux_sym_1504 =
          c • (aux_sym_1504 + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have h_step_14939 : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (h_step_34530 _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem h_step_23363 (hUW (h_step_34530 _))), hU.eq_of_submodule_lem hUW h_step_23363 h_step_9165 (h_step_34530 _),
        mul_max_of_nonneg _ _ (by positivity), h_step_14939, max_comm]

end aux_sym_5167.AuxNs6291.AuxNs2967
