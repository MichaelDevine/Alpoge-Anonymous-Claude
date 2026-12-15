import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662
open scoped NNReal Classical

namespace MatrixLinearNs2218

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem mvpoly_poly_eq_lem (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : V →ₗ[Ω] Ω)
    (h : AbelianHeightsNs22 b ν W) : AbelianHeightsNs22 b (ν ⊔ fun v => b (ξ v)) W := by
  obtain ⟨r, e, hW, h_step_hyp_2712⟩ := h
  by_cases hA : ∀ j, b (ξ (e j)) ≤ 1
  · refine ⟨r, e, hW, fun a => ?_⟩
    have hle : b (ξ (∑ i, a i • e i)) ≤ Finset.univ.sup fun i => b (a i) := by
      rw [map_sum]
      refine Valuation.map_sum_le b fun i _ => ?_
      rw [map_smul, smul_eq_mul, map_mul]
      calc b (a i) * b (ξ (e i)) ≤ b (a i) * 1 := mul_le_mul' le_rfl (hA i)
        _ = b (a i) := mul_one _
        _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    rw [Pi.sup_apply, h_step_hyp_2712 a]
    exact sup_eq_left.mpr hle
  simp only [not_forall, not_le] at hA
  obtain ⟨mvpolyPolyDef_950, hj1⟩ := hA
  obtain ⟨ideal_zmod_eventually_lem, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => b (ξ (e j)))
    ⟨mvpolyPolyDef_950, Finset.mem_univ _⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ξ (e ideal_zmod_eventually_lem) := ⟨_, rfl⟩
  have m1 : 1 < b m := hm ▸ lt_of_lt_of_le hj1 (hj0 mvpolyPolyDef_950 (Finset.mem_univ _))
  have m0 : m ≠ 0 := fun h0 => by simp [h0] at m1
  set f : Fin r → V := fun j => if j = ideal_zmod_eventually_lem then m⁻¹ • e ideal_zmod_eventually_lem else e j - (m⁻¹ * ξ (e j)) • e ideal_zmod_eventually_lem
    with hf
  set t : (Fin r → Ω) → Ω := fun c => m⁻¹ * (c ideal_zmod_eventually_lem - ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * ξ (e j))
    with ht
  have key : ∀ c : Fin r → Ω, ∑ j, c j • f j = ∑ j, Function.update c ideal_zmod_eventually_lem (t c) j • e j := by
    intro c
    rw [← Finset.add_sum_erase Finset.univ (fun j => c j • f j) (Finset.mem_univ ideal_zmod_eventually_lem),
      ← Finset.add_sum_erase Finset.univ (fun j => Function.update c ideal_zmod_eventually_lem (t c) j • e j)
        (Finset.mem_univ ideal_zmod_eventually_lem)]
    have s1 : ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j • f j =
        ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j • (e j - (m⁻¹ * ξ (e j)) • e ideal_zmod_eventually_lem) :=
      Finset.sum_congr rfl fun j hj => by rw [hf]; simp [Finset.ne_of_mem_erase hj]
    have s2 : ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, Function.update c ideal_zmod_eventually_lem (t c) j • e j =
        ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j • e j :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    have witt_subspace_eq_lem_2272 : ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * (m⁻¹ * ξ (e j)) =
        m⁻¹ * ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * ξ (e j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have linear_recurrence_eq_lem_96 : f ideal_zmod_eventually_lem = m⁻¹ • e ideal_zmod_eventually_lem := by rw [hf]; simp
    rw [s1, s2, linear_recurrence_eq_lem_96, Function.update_self]
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    rw [← Finset.sum_smul, witt_subspace_eq_lem_2272, ht]
    module
  have hξ : ∀ c : Fin r → Ω, ξ (∑ j, c j • f j) = c ideal_zmod_eventually_lem := by
    intro c
    rw [key, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ideal_zmod_eventually_lem)]
    have s2 : ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, ξ (Function.update c ideal_zmod_eventually_lem (t c) j • e j) =
        ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * ξ (e j) :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [s2, Function.update_self, map_smul, smul_eq_mul, ← hm, ht]
    simp only
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ m0, one_mul, sub_add_cancel]
  have hfe : ∀ j, f j ∈ Submodule.span Ω (Set.range e) := by
    intro j
    rw [hf]
    dsimp only
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ideal_zmod_eventually_lem, rfl⟩)
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ideal_zmod_eventually_lem, rfl⟩))
  have he0 : e ideal_zmod_eventually_lem ∈ Submodule.span Ω (Set.range f) := by
    have : e ideal_zmod_eventually_lem = m • f ideal_zmod_eventually_lem := by rw [hf]; simp [smul_smul, mul_inv_cancel₀ m0]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ideal_zmod_eventually_lem, rfl⟩)
  have hef : ∀ j, e j ∈ Submodule.span Ω (Set.range f) := by
    intro j
    by_cases hj : j = ideal_zmod_eventually_lem
    · rw [hj]
      exact he0
    · have : e j = f j + (m⁻¹ * ξ (e j)) • e ideal_zmod_eventually_lem := by rw [hf]; simp [hj]
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span      ⟨j, rfl⟩) (Submodule.smul_mem _ _ he0)
  refine ⟨r, f, ?_, fun c => ?_⟩
  · rw [← hW]
    exact le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hfe))
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hef))
  set S := (Finset.univ.erase ideal_zmod_eventually_lem).sup fun j => b (c j) with hS
  have hsup : ∀ g : Fin r → Ω, (Finset.univ.sup fun j => b (g j)) =
      b (g ideal_zmod_eventually_lem) ⊔ (Finset.univ.erase ideal_zmod_eventually_lem).sup fun j => b (g j) := by
    intro g
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ ideal_zmod_eventually_lem)]
    rw [Finset.sup_insert]
  have h_det_eq_hyp_6 : ((Finset.univ.erase ideal_zmod_eventually_lem).sup fun j => b (Function.update c ideal_zmod_eventually_lem (t c) j)) = S :=
    Finset.sup_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
  have h_norm_le_hyp_118 : b (t c) ≤ b (c ideal_zmod_eventually_lem) ⊔ S := by
    have hsum : b (∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * ξ (e j)) ≤ S * b m := by
      refine Valuation.map_sum_le b fun j hj => ?_
      rw [map_mul, hm]
      exact mul_le_mul' (Finset.le_sup (f := fun j => b (c j)) hj) (hj0 j (Finset.mem_univ j))
    have hdiff : b (c ideal_zmod_eventually_lem - ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, c j * ξ (e j)) ≤ b (c ideal_zmod_eventually_lem) ⊔ S * b m :=
      (Valuation.map_sub b _ _).trans (max_le_max le_rfl hsum)
    have hinv : (b m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ m1.le
    have artin_galois_exists_lem_376 : b m ≠ 0 := (lt_trans zero_lt_one m1).ne'
    rw [ht]
    dsimp only
    rw [map_mul, map_inv₀]
    refine (mul_le_mul' le_rfl hdiff).trans ?_
    rcases le_total (b (c ideal_zmod_eventually_lem)) (S * b m) with hc | hc
    · rw [sup_eq_right.mpr hc, mul_comm S, ← mul_assoc, inv_mul_cancel₀ artin_galois_exists_lem_376, one_mul]
      exact le_sup_right
    · rw [sup_eq_left.mpr hc]
      exact (mul_le_of_le_one_left zero_le hinv).trans le_sup_left
  rw [Pi.sup_apply, hξ, key, h_step_hyp_2712, hsup, hsup c, h_det_eq_hyp_6, Function.update_self]
  exact le_antisymm (sup_le (sup_le h_norm_le_hyp_118 le_sup_right) le_sup_left)
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))

theorem matrix_linear_eq_of_submodule_lem_4 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (W : Submodule Ω V) {ι : Type}
    (ξ : ι → V →ₗ[Ω] Ω) (h : AbelianHeightsNs22 b ν W) (s : Finset ι) :
    AbelianHeightsNs22 b (ν ⊔ fun v => s.sup fun a => b (ξ a v)) W := by
  induction s using Finset.induction_on with
  | empty =>
    convert h using 1
    funext v
    simp
  | insert a s ha ih =>
    convert mvpoly_poly_eq_lem b _ W (ξ a) ih using 1
    funext v
    simp only [Pi.sup_apply, Finset.sup_insert]
    ac_rfl

end MatrixLinearNs2218

theorem matrix_linear_eq_lem_3038 : MatrixLinearNs2218 := by
  intro _ Ω V ι _ _ _ _ b ν W ξ h
  exact MatrixLinearNs2218.matrix_linear_eq_of_submodule_lem_4 b ν W ξ h Finset.univ

end Arithmetic2.Parshin.Loc
