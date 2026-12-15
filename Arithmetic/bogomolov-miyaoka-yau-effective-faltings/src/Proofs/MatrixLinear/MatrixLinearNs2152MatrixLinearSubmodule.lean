import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2152MatrixLinearEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2152

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem matrix_linear_prop_of_submodule_lem_22 {n : ℕ}
    (ih : ∀ e f : Fin n → V, MatrixLinearNs1310 b ν e → MatrixLinearNs1310 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        MatrixLinearNs1310 b ν E ∧ MatrixLinearNs1310 b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : MatrixLinearNs1310 b ν e) (hf : MatrixLinearNs1310 b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        MatrixLinearNs1310 b ν E ∧ MatrixLinearNs1310 b ν' fun i => C i • E i := by
  have polynomial_rings_eq_lem_496 : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) polynomial_rings_eq_lem_496.le
  have matrix_linear_eq_zero_lem_1192 : MatrixLinearNs1310 b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : MatrixLinearNs1310 b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with h_step_hyp_27284
  have val_fld_5822 := MatrixLinearNs1310.sum_prop_lem_10 matrix_linear_eq_zero_lem_1192 (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have val_fld_6406 := MatrixLinearNs1310.matrix_linear_eq_lem_420 hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with h_step_hyp_23298
  set sum_eq_lem_1098 : Fin n → V := fun j => e j.succ with h_step_hyp_19504
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, h_step_hyp_27284, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range sum_eq_lem_1098) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range sum_eq_lem_1098) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [h_step_hyp_23298]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have core_arithmetic_eq_lem_4516 : MatrixLinearNs1310 b ν sum_eq_lem_1098 := MatrixLinearNs1310.computable_eq_lem_18 matrix_linear_eq_zero_lem_1192
  have matrix_eq_lem_1888 : MatrixLinearNs1310 b ν' fs := MatrixLinearNs1310.computable_eq_lem_18 val_fld_6406
  have h_mem_hyp_2074 : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range sum_eq_lem_1098) :=
    submodule_eq_of_lin_indep_lem_2 matrix_eq_lem_1888.nat_deg_eq_of_lin_indep_deriv_lem core_arithmetic_eq_lem_4516.nat_deg_eq_of_lin_indep_deriv_lem hmem
  obtain ⟨E', C', h_mem_hyp_1804, h_step_hyp_19246, h_step_hyp_7188⟩ := ih sum_eq_lem_1098 fs core_arithmetic_eq_lem_4516 matrix_eq_lem_1888 h_mem_hyp_2074
  have h_step_hyp_49826 : MatrixLinearNs1310 b ν (Fin.cons u E' : Fin (n + 1) → V) := MatrixLinearNs1310.matrix_linear_prop_of_submodule_lem_50 val_fld_5822 h_step_hyp_19246 h_mem_hyp_1804
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, h_step_hyp_49826, ?_⟩
  · refine submodule_eq_of_lin_indep_lem_2 h_step_hyp_49826.nat_deg_eq_of_lin_indep_deriv_lem he.nat_deg_eq_of_lin_indep_deriv_lem fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range sum_eq_lem_1098) := h_mem_hyp_1804 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine MatrixLinearNs1310.matrix_linear_prop_of_submodule_lem_50 (x := fs) val_fld_6406 h_step_hyp_7188 ?_
    refine submodule_eq_of_lin_indep_lem_2 h_step_hyp_7188.nat_deg_eq_of_lin_indep_deriv_lem matrix_eq_lem_1888.nat_deg_eq_of_lin_indep_deriv_lem fun i => ?_
    rw [h_mem_hyp_2074, ← h_mem_hyp_1804]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem CoreArithmeticStruct82 (n : ℕ) :
    ∀ e f : Fin n → V, MatrixLinearNs1310 b ν e → MatrixLinearNs1310 b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        MatrixLinearNs1310 b ν E ∧ MatrixLinearNs1310 b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => MatrixLinearNs1310.submodule_mem_lem_4 (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, artin_galois_exists_lem_838⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((artin_galois_exists_lem_838 (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.core_arithmetic_eq_zero_lem_6] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, h_step_hyp_49826, h_eq_hyp_4186⟩ := matrix_linear_prop_of_submodule_lem_22 ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (MatrixLinearNs1310.artin_galois_eq_lem_134 he τ) (MatrixLinearNs1310.artin_galois_eq_lem_134 hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact artin_galois_exists_lem_838 (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), h_step_hyp_49826, h_eq_hyp_4186⟩

theorem sum_eq_of_submodule_lem_30 {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (h_step_hyp_56284 : MatrixDetSumStruct4)
    (hE : Submodule.span Ω (Set.range E) = W) (h_step_hyp_49826 : MatrixLinearNs1310 b ν E) (h_eq_hyp_4186 : MatrixLinearNs1310 b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, matrixLinearDef_900 (b (C i)) := by
  have : FiniteDimensional Ω W := AbelianHeightsNs22.matrix_linear_eq_lem_48 ⟨r, E, hE, h_step_hyp_49826⟩
  have val_fld_5594 : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := h_eq_hyp_4186.apply i
    simp only [hi, zero_smul] at h1
    rw [h_eq_hyp_4186.core_arithmetic_eq_zero_lem_6] at h1
    exact zero_ne_one h1
  let τ := finCongr (AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_49826 hE)
  have h_exp_le_hyp_114 : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, ArtinGaloisStruct12 W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [h_exp_le_hyp_114]; exact core_arithmetic_mem_lem_1252 W i
  choose G' hG using fun i => MatrixLinearNs1310.submodule_mem_lem_4 (ArtinGaloisStruct12 W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : convex_measure_eq_lem_7024 Ω ν (ArtinGaloisStruct12 W) = b G.det := by
    rw [show ArtinGaloisStruct12 W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact h_step_hyp_56284 Ω V b ν _ (E ∘ τ) G (MatrixLinearNs1310.artin_galois_eq_lem_134 h_step_hyp_49826 τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have matrix_linear_eq_lem_4296 : convex_measure_eq_lem_7024 Ω ν' (ArtinGaloisStruct12 W) = b (G * D).det := by
    have h1 : ArtinGaloisStruct12 W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (val_fld_5594 _), mul_one]
    rw [h1]
    exact h_step_hyp_56284 Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (MatrixLinearNs1310.artin_galois_eq_lem_134 h_eq_hyp_4186 τ)
  have h_ne_zero_hyp_1506 : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (lin_indep_submodule_eq_lem_10 W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr h_ne_zero_hyp_1506
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (val_fld_5594 _))
  unfold drop
  rw [hv1, matrix_linear_eq_lem_4296, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, artin_galois_le_lem_1172 hbG
    (Finset.prod_ne_zero_iff.mpr hP), sum_prod_mem_lem_42 _ _ hP]
  simp only [map_inv₀, log_le_lem_40, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => matrixLinearDef_900 (b (C i))

end MatrixLinearNs2152

open MatrixLinearNs2152 in
theorem matrix_linear_eq_lem_5622 : IsMatrixLinearEqPred1764 := by
  intro _ h_step_hyp_56284 Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, core_arithmetic_eq_lem_4516, h_eq_hyp_944⟩ := hν
  obtain ⟨r', f, matrix_eq_lem_1888, h_eq_hyp_5726⟩ := hν'
  obtain rfl : r' = r := (AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_5726 matrix_eq_lem_1888).symm.trans (AbelianHeightsNs22.finrank_matrix_eq_lem h_eq_hyp_944 core_arithmetic_eq_lem_4516)
  obtain ⟨E, C, hE, h_step_hyp_49826, h_eq_hyp_4186⟩ := CoreArithmeticStruct82 r' e f h_eq_hyp_944 h_eq_hyp_5726 (matrix_eq_lem_1888.trans core_arithmetic_eq_lem_4516.symm)
  exact ⟨r', E, C, hE.trans core_arithmetic_eq_lem_4516, h_step_hyp_49826, h_eq_hyp_4186, sum_eq_of_submodule_lem_30 h_step_hyp_56284 (hE.trans core_arithmetic_eq_lem_4516) h_step_hyp_49826 h_eq_hyp_4186⟩

end Arithmetic2.CoreArithmeticNs3662
