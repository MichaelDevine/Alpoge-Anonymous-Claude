module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs38
open MatrixLinearNs370
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : towerBound → A}

theorem core_arithmetic_mem_lem_206 (hT : MatrixLinearNs1134 T) (K : AddSubgroup A) (x : A) : card_abs_prod_le_lem (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have deriv_norm_eventually_lem := hT.comp (convex_measure_prop_of_surj_lem_8 (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← deriv_norm_eventually_lem.2 (QuotientAddGroup.mk' K x)]
  exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem core_arithmetic_le_lem_1726 (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem core_arithmetic_prop_lem_1170 (hT : MatrixLinearNs1134 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (det_exists_lem_30 : e.ker = f.ker ⊔ f'.ker) :
    ConvexMeasureNs2060 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have matrix_det_deriv_eq_lem_18 : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (det_exists_lem_30 ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have h_step_hyp_12876 : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (det_exists_lem_30 ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : card_abs_prod_le_lem (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← core_arithmetic_mem_lem_206 hT _ x]
      refine CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (matrix_det_deriv_eq_lem_18 h)
    have h₂ : card_abs_prod_le_lem (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← core_arithmetic_mem_lem_206 hT _ x, ← det_exists_lem_30]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => e.sub_mem_ker_iff.symm
    have h₃ : card_abs_prod_le_lem (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← core_arithmetic_mem_lem_206 hT _ x]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => (and_iff_left_of_imp matrix_det_deriv_eq_lem_18).trans f.sub_mem_ker_iff.symm
    have h₄ : card_abs_prod_le_lem (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← core_arithmetic_mem_lem_206 hT _ x]
      exact CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => (and_iff_left_of_imp h_step_hyp_12876).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      core_arithmetic_le_lem_1726]
  ·
    rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (det_exists_lem_30 ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (matrix_det_deriv_eq_lem_18 hf).trans ht⟩

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs38
