module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs38
open MatrixLinearNs370 CombinatoricsGraphNs104
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup Θ] {T : towerBound → A}

theorem core_arithmetic_mem_lem_206 (hT : MatrixLinearNs1134 T) (K : AddSubgroup A) (x : A) :
    card_abs_prod_le_lem (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have hc : (Finset.univ.filter (· - x ∈ K)).card = Nat.card K := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    exact Finset.card_nbij' (· - x) (· + x) (fun a ha => by simpa using ha)
      (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hT (· - x ∈ K), ComplexAnalyticNs196.card_abs_prod_le_lem, hc, Fintype.card_eq_nat_card,
    ← K.card_mul_index, Nat.cast_mul, ← div_div, div_self hK]

omit [Fintype A] in
theorem core_arithmetic_le_lem_1726 (K K' : AddSubgroup A) :
    (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_left : K ⊓ K' ≤ K), AddSubgroup.inf_relIndex_left,
    ← AddSubgroup.relIndex_mul_index (le_sup_right : K' ≤ K ⊔ K'),
    AddSubgroup.relIndex_sup_right]
  ring

theorem core_arithmetic_prop_lem_1170 (hT : MatrixLinearNs1134 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ)
    (det_exists_lem_30 : e.ker = f.ker ⊔ f'.ker) : ConvexMeasureNs2060 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  have hle : f.ker ≤ e.ker := det_exists_lem_30 ▸ le_sup_left
  have hle' : f'.ker ≤ e.ker := det_exists_lem_30 ▸ le_sup_right
  refine ⟨hT.1.comp _, hT.1.comp _, hT.1.comp _, fun c z t => ?_⟩
  simp only [Function.comp_apply]
  by_cases h : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := h
    simp only [← AddMonoidHom.sub_mem_ker_iff, ← AddSubgroup.mem_inf, inf_eq_left.2 hle,
      inf_eq_left.2 hle', core_arithmetic_mem_lem_206 hT, one_div_mul_one_div, ← Nat.cast_mul]
    rw [det_exists_lem_30, core_arithmetic_le_lem_1726]
  · rw [convex_measure_eq_zero_lem_50 fun ω hω => h ⟨T ω, hω⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! coeff_ne_zero_of_val_lem
    obtain ⟨ω, rfl, rfl⟩ : ∃ ω, f (T ω) = c ∧ e (T ω) = t :=
      not_forall_not.1 fun h0 => coeff_ne_zero_of_val_lem.1 (convex_measure_eq_zero_lem_50 h0)
    obtain ⟨ω', rfl, he⟩ : ∃ ω', f' (T ω') = z ∧ e (T ω') = e (T ω) :=
      not_forall_not.1 fun h0 => coeff_ne_zero_of_val_lem.2 (convex_measure_eq_zero_lem_50 h0)
    obtain ⟨k, hk, k', hk', h_le_hyp_916⟩ :=
      AddSubgroup.mem_sup.1 (det_exists_lem_30 ▸ e.sub_mem_ker_iff.2 he : T ω' - T ω ∈ _)
    refine h ⟨T ω' - k', ?_, ?_, by rw [map_sub, hle' hk', sub_zero, he]⟩ <;>
      rw [← AddMonoidHom.sub_mem_ker_iff]
    · rwa [sub_right_comm, ← h_le_hyp_916, add_sub_cancel_right]
    · simpa using hk'

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs38
