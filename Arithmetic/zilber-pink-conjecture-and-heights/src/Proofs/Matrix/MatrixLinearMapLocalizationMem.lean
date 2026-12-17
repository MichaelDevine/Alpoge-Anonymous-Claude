import Proofs.Matrix.MatrixSubmoduleLinearMapEq37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs6908
open Matrix Complex aux_sym_3199 aux_sym_6671.L
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
open Lie (aux_sym_1028)

variable {D : AuxStruct54} {g g' : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}

theorem aux_mem_lem_179 (aux_sym_10256 : F.aux_sym_3740) (h : aux_sym_3254 y U ρ τ i) : aux_sym_822 τ ∈ Algebra.adjoin ℝ (aux_sym_4055 ℝ '' insert i (ρ '' U)) := by
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U y h.re.1.1).2.2.1
  refine Algebra.adjoin_le ?_ (h.aux_sym_822 a a1 a2)
  rintro _ (rfl | rfl)
  · exact aux_mem_lem_2574 a a1
  · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩

theorem aux_lem_21419 (l1 : aux_sym_9078.AuxNs382) (aux_sym_10256 : F.aux_sym_3740) : auxDef_8587 := fun D g => ⟨0, fun y U ρ τ i h => by
  have t := h.re.2.1
  have p := ((l1 g).1 _ t).2.2.1
  have aux_sym_519 : ∀ b ∈ aux_sym_4879 U ρ i, aux_sym_4055 ℝ b * aux_sym_822 τ = aux_sym_822 τ * aux_sym_4055 ℝ b ∧ aux_sym_92 b ∈ aux_sym_4879 U ρ i := fun b m =>
    ⟨(aux_sym_6257 (aux_mem_lem_179 aux_sym_10256 h) (by rintro _ ⟨c, n, rfl⟩; rw [← map_mul, ← map_mul, m c n])).symm, fun c n => by
      have := aux_eq_lem_2801 (m c n).symm (aux_eq_lem_14582 h c n) (aux_eq_lem_14582 h c n)
      rw [mul_neg, neg_mul, neg_inj] at this
      exact this.symm⟩
  refine ⟨?_, aux_lem_11155 p fun b m => ⟨_, Algebra.subset_adjoin ⟨_, (aux_sym_519 b m).2, aux_eq_lem_12815 ℝ b⟩, aux_eq_lem_6915 l1 t t (aux_sym_519 b m).1⟩, aux_sym_519,
    fun m l _ m0 => le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · obtain ⟨π, a, b, c⟩ := matrix_trace_eq_of_submodule_lem (A := (aux_sym_1863 U ρ i).toSubmodule) (aux_lem_11155 p fun x m => by
      obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_eq_lem_11378 (Q := aux_sym_9137 τ) (s := aux_sym_4055 ℝ '' insert i (ρ '' U)) (by
        rintro _ ⟨c, n, rfl⟩
        rcases n with rfl | ⟨x, a, rfl⟩
        · refine ⟨_, ?_, aux_eq_lem_6915 l1 t t (aux_sym_519 _ (aux_mem_lem_1306 h)).1⟩
          rw [← aux_eq_lem_12815, aux_eq_lem_14582 h _ (.inl rfl), map_neg]
          exact neg_mem (Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩)
        · have := (aux_lem_13155 l1 D g U ρ y τ h.re _ (aux_sym_7515 a)).1
          rw [aux_eq_lem_11698, ← mul_neg] at this
          exact ⟨_, neg_mem (aux_mem_lem_2574 _ (aux_mem_lem_908 h.re.1.1 _ (aux_sym_7515 a))), this⟩)
        (mem_of_matrix_subalgebra_lem (fun x m => Algebra.subset_adjoin (Set.mem_image_of_mem _ m)) m)
      exact ⟨z, aux_lem_7105 aux_sym_7014, aux_sym_619⟩)
    exact ⟨_, _, of_matrix_trace_lem π a b c⟩
  · rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inl rfl), rfl⟩
    · exact Subalgebra.smul_mem _ (aux_lem_7105 (aux_mem_lem_2574 x a.1)) _
  · rintro _ ⟨a, n, rfl⟩
    refine mem_of_matrix_subalgebra_lem ?_ n
    rintro _ (rfl | ⟨x, a, rfl⟩)
    · exact Algebra.subset_adjoin (.inl rfl)
    · obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      have d0 : ((d : ℤ) : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero d)
      have k : (m : ℚ_[l]) • aux_sym_6249 ρ ℚ_[l] (fun j => ((((d : ℤ) : ℚ) • x) j : ℚ_[l])) ∈ aux_sym_4881 U ρ i m l :=
        .inr ⟨_, ⟨aux_mem_lem_1228 (U.smul_mem _ a), fun j => by
          obtain ⟨z, e⟩ := e j
          have : (((d : ℤ) : ℚ) • x) j = (z : ℚ) := by simpa using e.symm
          simp only [this, Rat.cast_intCast]
          exact intCast_mem _ z⟩, rfl⟩
      have k := Subalgebra.smul_mem _ (Algebra.subset_adjoin (R := ℚ_[l]) k) ((m : ℚ_[l]) * (d : ℤ))⁻¹
      rw [aux_eq_lem_6151, map_smul, show (((d : ℤ) : ℚ) • ρ x).map Rat.cast = _ from aux_eq_lem_9471 (K := ℚ_[l]) _ _, smul_smul, smul_smul,
        Rat.cast_intCast, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') d0), one_smul] at k
      exact k⟩

end aux_sym_6671.aux_sym_4958.AuxNs6908
