import Proofs.MatrixLinear.AllDegreesFormMatrixLinearEq
import Proofs.MatrixLinear.AllDegreesFormNormExistsLin
import Proofs.MatrixLinear.AllDegreesFormLinIndepEq

namespace Arithmetic2.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def matrixLinearDef_1288 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

private theorem norm_ne_zero_lem_50 (v x : E) : matrixLinearDef_1288 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem norm_ne_zero_lem_40 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) (x : E) : ⟪v, matrixLinearDef_1288 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [norm_ne_zero_lem_50, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]

private theorem norm_ne_zero_lem_86 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) : matrixLinearDef_1288 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [norm_ne_zero_lem_50, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem norm_ne_zero_lem_90 (v x : E) : x - matrixLinearDef_1288 v x ∈ ℝ ∙ v := by
  rw [norm_ne_zero_lem_50, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem norm_eq_zero_lem_6 {v : E} (core_arithmetic_eq_lem_15176 : v ≠ 0) (x : E) : ‖matrixLinearDef_1288 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪matrixLinearDef_1288 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (matrixLinearDef_1288 v x), norm_ne_zero_lem_40 core_arithmetic_eq_lem_15176, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [norm_ne_zero_lem_50, sub_add_cancel, ← norm_ne_zero_lem_50] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem abs_eq_lem_1074 : LinIndepSubmoduleStruct2 := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, h_step_hyp_16782, abs_sum_le_lem_246, h_step_hyp_36904⟩ := norm_exists_of_lin_indep_lem_2 b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ h_step_hyp_16782)
      by_contra coeff_ne_zero_of_val_lem
      have h1 := h_step_hyp_36904 _ hw (smul_ne_zero (sub_ne_zero.2 coeff_ne_zero_of_val_lem) abs_sum_le_lem_246)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 abs_sum_le_lem_246
      nlinarith
    obtain ⟨b', hb', h_mem_hyp_2074, h_ne_zero_hyp_1856⟩ := lin_indep_eq_lem_58 b hb v h_step_hyp_16782 hprim
    rw [← h_mem_hyp_2074] at h_step_hyp_16782 h_step_hyp_36904 hprim
    have h_lin_indep_hyp_82 : LinearIndependent ℝ fun j : Fin d => matrixLinearDef_1288 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, h_ne_zero_hyp_1856, norm_ne_zero_lem_50, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', h_step_hyp_62898, h_step_hyp_41060, h_step_hyp_60000⟩ := ih _ h_lin_indep_hyp_82
    have h_mem_hyp_882 : ∀ x ∈ span ℤ (Set.range b'), matrixLinearDef_1288 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [h_step_hyp_41060]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [h_ne_zero_hyp_1856, norm_ne_zero_lem_86 abs_sum_le_lem_246]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => matrixLinearDef_1288 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), matrixLinearDef_1288 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l h_step_hyp_45838 h_step_hyp_50672 using fun j => hlift (c' j) (h_step_hyp_41060 ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have h_step_hyp_20000 : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact h_step_hyp_16782
        | succ j => rw [hBs]; exact h_step_hyp_45838 j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (h_mem_hyp_882 x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (h_step_hyp_45838 j))
        have hy0 : matrixLinearDef_1288 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, h_step_hyp_50672, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← norm_ne_zero_lem_50]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have h_lin_indep_hyp_110 : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_step_hyp_27034 := congrArg (matrixLinearDef_1288 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at h_step_hyp_27034
      simp only [map_smul, hB0, hBs, norm_ne_zero_lem_86 abs_sum_le_lem_246, h_step_hyp_50672, smul_zero, zero_add] at h_step_hyp_27034
      have hs := Fintype.linearIndependent_iff.1 h_step_hyp_62898 _ h_step_hyp_27034
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right abs_sum_le_lem_246
      | succ j => exact hs j
    have h_step_hyp_47296 : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have h_step_hyp_1006 : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [norm_eq_lem_130]
      congr 1
      funext k
      rw [hB0, hBs, ← norm_ne_zero_lem_50, h_step_hyp_50672]
    refine ⟨B, h_lin_indep_hyp_110, h_step_hyp_20000.trans h_mem_hyp_2074, fun i x hx hxS y hy => ?_⟩
    rw [h_step_hyp_20000] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [h_step_hyp_47296, hy, sub_zero]
      exact h_step_hyp_36904 x hx hxS
    | succ j =>
      rw [h_step_hyp_1006]
      have h_mem_hyp_2832 : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have h_mem_hyp_1764 : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), matrixLinearDef_1288 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := matrixLinearDef_1288 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, norm_ne_zero_lem_86 abs_sum_le_lem_246]; exact zero_mem _
        | succ k => rw [hBs, h_step_hyp_50672]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, matrixLinearDef_1288 v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (matrixLinearDef_1288 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, h_step_hyp_50672]⟩
        obtain ⟨s, hs, log_height_finrank_log_le_lem_8⟩ := hT hz
        have hz' : z = s - (s - matrixLinearDef_1288 v s) + (z - matrixLinearDef_1288 v z) := by rw [log_height_finrank_log_le_lem_8]; abel
        rw [hz']
        exact add_mem (sub_mem hs (h_mem_hyp_2832 (norm_ne_zero_lem_90 v s))) (h_mem_hyp_2832 (norm_ne_zero_lem_90 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖matrixLinearDef_1288 v x - matrixLinearDef_1288 v y‖ :=
            h_step_hyp_60000 j _ (h_mem_hyp_882 x hx) (fun h => hxS (hpre x h)) _ (h_mem_hyp_1764 y hy)
        _ = ‖matrixLinearDef_1288 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := norm_eq_zero_lem_6 abs_sum_le_lem_246 _

end Arithmetic2.AllDegreesForm
