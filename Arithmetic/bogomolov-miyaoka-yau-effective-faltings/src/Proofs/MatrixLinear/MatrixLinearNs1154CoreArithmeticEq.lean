import Proofs.MatrixLinear.MatrixLinearNs1154MatrixLinearNs1822

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs1154

open Arithmetic2.CoreArithmeticNs3662
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem core_arithmetic_eq_lem_2008 {N : CoreArithmeticNs172 L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem sum_eq_lem_692 {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem matrix_linear_eq_lem_12568 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem matrix_linear_prop_of_matrix_det_lem_12 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : MatrixLinearNs1822 b.1 μ (Submodule.span Ω (Set.range e)))
    (h_step_hyp_7160 : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (matrix_linear_le_lem_796 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.ConvexMeasureNs1152 γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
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
    simp [hU.core_arithmetic_eq_zero_lem_6]
  | succ k ih =>
    intro hk
    obtain ⟨g, h_le_hyp_7400, hg0, hgne, h_eq_hyp_8004⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have h_step_hyp_45142 : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h_step_hyp_45142 _)
    have h_mem_hyp_2680 : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set IsCoreArithmeticLePred110 : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single IsCoreArithmeticLePred110 1
    have h_dvd_hyp_62 : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = IsCoreArithmeticLePred110
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => sum_eq_lem_692 e g p a
    obtain ⟨u, hu, hbu⟩ := h_step_hyp_7160 U hUW _ (h_step_hyp_45142 p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have h_lt_hyp_842 : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (h_step_hyp_45142 p) (hUW (h_mem_hyp_2680 a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz IsCoreArithmeticLePred110
      simp [p, hg0 _ IsCoreArithmeticLePred110 le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, h_cont_hyp_126, h_mem_hyp_154, h_sum_lt_hyp, h_step_hyp_55210⟩ := happ (Finset.univ.image a0)
    have h_mem_hyp_476 : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h_step_hyp_21720 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h_mem_hyp_154 a ha)
    have h_step_hyp_29594 : ∀ m : ℕ, b.ConvexMeasureNs1152 (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact h_cont_hyp_126 a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (h_step_hyp_29594 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, core_arithmetic_eq_lem_2008 _ (h_dvd_hyp_62 j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, core_arithmetic_eq_lem_2008 _ (h_le_hyp_7400 i j)]
    have core_arithmetic_le_lem_1142 : (n : Ω) ≠ 0 := by
      intro h
      have h1 := matrix_linear_le_lem_796 n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set h_step_hyp_51890 : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have h_mem_hyp_3768 : ∀ i, h_step_hyp_51890 i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => h_step_hyp_21720 m _ (h_mem_hyp_476 i))
    have h_step_hyp_47098 : ∀ i, γ (h_step_hyp_51890 i) = h_step_hyp_51890 i := by
      intro i
      simp only [h_step_hyp_51890, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, h_sum_lt_hyp _ (h_mem_hyp_476 i)] at e1 e2
      linear_combination e2 - e1
    have h_step_hyp_24440 : μ (∑ j, p j • e j - ∑ i, h_step_hyp_51890 i • x i) ≤ d := by
      have IsConvexMeasureExistsPred82 : ∀ j, p j - ∑ i, h_step_hyp_51890 i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ core_arithmetic_le_lem_1142, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [h_step_hyp_51890, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, h_step_hyp_51890 i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, IsConvexMeasureExistsPred82, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (h_step_hyp_45142 p) (hUW (h_mem_hyp_2680 _))),
        map_inv₀, matrix_linear_le_lem_796 n hn.ne', inv_one, one_mul]
      refine (hU.log_card_sum_le_lem_2 _ _ fun m => W.sub_mem (h_step_hyp_45142 p) (hUW (h_mem_hyp_2680 _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have h_lt_hyp_2054 : 0 < ε := div_pos h_lt_hyp_842 (by positivity)
    choose a' h_step_hyp_8392 h_step_hyp_36010 using fun i => h_step_hyp_55210 (h_step_hyp_51890 i) (h_mem_hyp_3768 i) (h_step_hyp_47098 i) ε h_lt_hyp_2054
    set mvpolyPolySuppDef_90 : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have h_mem_hyp_4304 : ∀ j, mvpolyPolySuppDef_90 j ∈ N.1 := fun j =>
      sub_mem (h_dvd_hyp_62 j) (sum_mem fun i _ => mul_mem (h_step_hyp_8392 i) (h_le_hyp_7400 i j))
    have h_step_hyp_44960 : ∀ j : Fin r, k + 1 ≤ j.1 → mvpolyPolySuppDef_90 j = 0 := by
      intro j hj
      have hjk : j ≠ IsCoreArithmeticLePred110 := fun h => by rw [h] at hj; simp [IsCoreArithmeticLePred110] at hj
      simp [mvpolyPolySuppDef_90, p, hjk, fun i => hg0 i j (by omega)]
    set polynomial_rings_exists_lem_116 := ∑ j, mvpolyPolySuppDef_90 j • e j
    have h_step_hyp_19528 : polynomial_rings_exists_lem_116 = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have h_mem_hyp_1856 : polynomial_rings_exists_lem_116 ∈ W := h_step_hyp_45142 mvpolyPolySuppDef_90
    have h_le_hyp_8696 : ∀ u ∈ U, d ≤ μ (polynomial_rings_exists_lem_116 + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (h_mem_hyp_2680 _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = polynomial_rings_exists_lem_116 + ∑ i, c i • x i := by
        rw [h_step_hyp_19528]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have h_le_hyp_8920 : μ polynomial_rings_exists_lem_116 ≤ d := by
      have h1 : polynomial_rings_exists_lem_116 = (∑ j, p j • e j - ∑ i, h_step_hyp_51890 i • x i) + ∑ i, (h_step_hyp_51890 i - a' i) • x i := by
        rw [h_step_hyp_19528]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (h_step_hyp_45142 p) (hUW (h_mem_hyp_2680 _))) _ (hUW (h_mem_hyp_2680 _))).trans (max_le h_step_hyp_24440 ?_)
      rw [h_eq_hyp_8004]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (h_step_hyp_51890 i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (h_step_hyp_36010 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have h_le_hyp_2512 : ∀ u ∈ U, μ polynomial_rings_exists_lem_116 ≤ μ (polynomial_rings_exists_lem_116 + u) := fun u hu => h_le_hyp_8920.trans (h_le_hyp_8696 u hu)
    have h_ne_zero_hyp_1928 : polynomial_rings_exists_lem_116 ≠ 0 := by
      intro h0
      have h1 := h_le_hyp_8696 0 U.zero_mem
      rw [h0, add_zero, hU.core_arithmetic_eq_zero_lem_6] at h1
      exact (not_le.mpr h_lt_hyp_842) h1
    refine ⟨Fin.snoc g mvpolyPolySuppDef_90, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_mem_hyp_4304 j
      · simpa using h_le_hyp_7400 i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_step_hyp_44960 j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_ne_zero_hyp_1928
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, matrix_linear_eq_lem_12568]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h_eq_hyp_8004 fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • polynomial_rings_exists_lem_116) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ polynomial_rings_exists_lem_116)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • polynomial_rings_exists_lem_116 =
          c • (polynomial_rings_exists_lem_116 + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have h_step_hyp_16948 : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (h_mem_hyp_2680 _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem h_mem_hyp_1856 (hUW (h_mem_hyp_2680 _))), hU.matrix_linear_eq_of_submodule_lem_2 hUW h_mem_hyp_1856 h_le_hyp_2512 (h_mem_hyp_2680 _),
        mul_max_of_nonneg _ _ (by positivity), h_step_hyp_16948, max_comm]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs1154
