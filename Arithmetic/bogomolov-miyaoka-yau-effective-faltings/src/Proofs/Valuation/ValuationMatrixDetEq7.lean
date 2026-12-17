import Proofs.Derivation.DerivationMatrixDet29
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace ValuationMatrixNs7

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem eq_of_matrix_lem_767 (hN : aux_decl_590 Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : AuxNs3290 b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    aux_sym_10069 Ω μ (fun i => ∑ j, M i j • y j) = b M.det * aux_sym_10069 Ω μ y := by
  choose Y hY using fun i => AuxNs3290.aux_sym_143 (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.aux_sym_3275 μ m φ (M * Matrix.of Y) hφ, h1, hN.aux_sym_3275 μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem aux_sym_8681 (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : aux_sym_10069 Ω μ y ≤ aux_sym_10069 Ω μ' y := by
  unfold aux_sym_10069
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem le_of_nnreal_lem_198 (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : aux_sym_10069 Ω μ y ≤ 1 := by
  unfold aux_sym_10069
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end ValuationMatrixNs7

theorem aux_lem_10895 : auxDef_13622 := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c aux_sym_5150
  obtain ⟨-, h_step_52035, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, h_step_35341, h_step_45958⟩, -⟩ := (hA.mean L Ω t hb).aux_sym_4795 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, aux_sym_3619] at h_step_45958; linarith
  have hN := hA.norm Ω F F b.1
  have hon : AuxNs3290 b.1 (C.ν 2 b) fun i => c i • q i := aux_sym_5150.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.aux_eq_zero_lem_15] at h1
    exact zero_ne_one h1
  have h_step_14299 : ∀ i, q i ∈ C.X.R 2 0 := fun i => aux_sym_5150.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have aux_sym_7598 : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (h_step_14299 i)
    · rw [← aux_sym_5150.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← aux_sym_7598, finrank_span_eq_card hon.lin_indep_lem, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, aux_sym_6822, h_step_40420⟩ := h_step_52035.1 b
  have h_step_13460 : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← aux_sym_6822, finrank_span_eq_card h_step_40420.lin_indep_lem, Fintype.card_fin]
  subst h_step_13460
  set e := fun i => c i • q i with he
  set k := fun i => if aux_sym_6360 (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have aux_sym_6142 : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have h_step_47642 : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, h_step_35341]
  set d := fun i => k i * (c i)⁻¹ with hd
  have aux_sym_6653 : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (aux_sym_6142 i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have h_step_22689 : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have h_step_10860 : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h_step_8676 : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (h_step_10860 i)
  have h_step_10961 : ∀ i, q' i ∈ C.X.R 2 0 := fun i => aux_sym_7598 ▸ h_step_8676 i
  have h_step_34060 : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [aux_sym_6822]; exact h_step_10961 i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have h_step_40152 : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (aux_sym_6653 i)
  have h_step_3712 : ∀ i, aux_sym_6360 (b.1 (d i)) = (if aux_sym_6360 (b.1 (c i)) = 0 then 0 else b.aux_sym_303 C.N) - aux_sym_6360 (b.1 (c i)) := by
    intro i
    have h_step_2843 : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (aux_sym_6142 i)
    show aux_sym_6360 (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, aux_lem_10854 h_step_2843 (inv_ne_zero (hbc i)), aux_eq_lem_503]
    simp only [hk]
    split_ifs
    · rw [map_one, aux_sym_1385]; ring
    · rw [h_step_45958]; ring
  have h_step_39534 : ∀ i, 0 ≤ aux_sym_6360 (b.1 (d i)) := fun i => by
    rw [h_step_3712]; have h1 := aux_sym_5150.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have h_step_38113 : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := h_step_39534 i
    simp only [aux_sym_6360, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have h_step_24901 : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨h_step_10961 i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, h_step_47642 i⟩
        rw [h_step_22689, Algebra.smul_def, map_mul, C.aux_sym_1933, hfix, aux_sym_5150.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (h_step_10860 i), hon.apply i, mul_one]
        exact h_step_38113 i
    unfold AuxNs409.hat aux_sym_156
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    AuxNs3290.aux_sym_143 (e := e) (aux_sym_363 (C.X.R 2 0) i) (by rw [aux_sym_7598]; exact aux_sym_10392 _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with h_step_20107
  have hbase : aux_sym_363 (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (aux_sym_6653 j), mul_one]
  have h_step_508 : aux_sym_10069 Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.aux_sym_3275 _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < aux_sym_10069 Ω (C.ν 2 b) q' := by
    rw [h_step_508]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (h_step_40152 i)
  have hmono := ValuationMatrixNs7.aux_sym_8681 (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) h_step_10961 fun v aux_sym_6589 => (hle b v aux_sym_6589).1
  have h_step_47541 : 0 < aux_sym_10069 Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have h_step_22516 : aux_sym_10069 Ω (C.hat 2 b) q' ≤ 1 := ValuationMatrixNs7.le_of_nnreal_lem_198 _ q' h_step_24901
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0).card : ℝ) * b.aux_sym_303 C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, ValuationMatrixNs7.eq_of_matrix_lem_767 hN (C.ν 2 b) e q' hon h_step_8676 M, ValuationMatrixNs7.eq_of_matrix_lem_767 hN (C.hat 2 b) f q' h_step_40420 h_step_34060 M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [aux_lem_10854 hM hpos.ne', aux_lem_10854 hM h_step_47541.ne']
  have h1 : 0 ≤ aux_sym_6360 (aux_sym_10069 Ω (C.hat 2 b) q') := by
    have := aux_sym_6850 h_step_47541 h_step_22516; rwa [aux_sym_1385] at this
  have h2 : aux_sym_6360 (aux_sym_10069 Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0).card : ℝ) * b.aux_sym_303 C.N := by
    rw [h_step_508, sum_prod_eq_of_nnreal_lem _ _ fun i _ => h_step_40152 i]
    calc ∑ i, aux_sym_6360 (b.1 (d i)) ≤ ∑ i, (if aux_sym_6360 (b.1 (c i)) = 0 then 0 else b.aux_sym_303 C.N) :=
          Finset.sum_le_sum fun i _ => by rw [h_step_3712]; linarith [(aux_sym_5150.size i).1]
      _ = ∑ i ∈ univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0, b.aux_sym_303 C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : aux_sym_6360 (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
