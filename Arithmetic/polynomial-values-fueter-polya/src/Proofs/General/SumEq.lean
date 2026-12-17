module
public import Proofs.General.AuxModule58

@[expose] public section
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs142
open aux_sym_1256
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T : aux_sym_1797 → A}

theorem aux_eq_lem_2512 (hT : AuxNs2909 T) (K : AddSubgroup A) (x : A) : aux_sym_297 (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have : Fintype (A ⧸ K) := Fintype.ofFinite _
  have aux_sym_4795 := hT.comp (aux_lem_30302 (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← aux_sym_4795.2 (QuotientAddGroup.mk' K x)]
  exact aux_sym_1069.aux_eq_lem_4678 fun ω => QuotientAddGroup.eq_iff_sub_mem.symm

omit [Fintype A] in
theorem aux_eq_lem_4167 (K K' : AddSubgroup A) : (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right : K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left : K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]

theorem aux_lem_10030 (hT : AuxNs2909 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ) (aux_sym_5181 : e.ker = f.ker ⊔ f'.ker) :
    AuxNs6388 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have aux_sym_7073 : ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (aux_sym_5181 ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have h_step_11368 : ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (aux_sym_5181 ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁ : aux_sym_297 (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / (f.ker ⊓ f'.ker).index := by
      rw [← aux_eq_lem_2512 hT _ x]
      refine aux_sym_1069.aux_eq_lem_4678 fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (aux_sym_7073 h)
    have h₂ : aux_sym_297 (fun ω => e (T ω) = e x) = 1 / (f.ker ⊔ f'.ker).index := by
      rw [← aux_eq_lem_2512 hT _ x, ← aux_sym_5181]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω => e.sub_mem_ker_iff.symm
    have h₃ : aux_sym_297 (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1 / f.ker.index := by
      rw [← aux_eq_lem_2512 hT _ x]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω => (and_iff_left_of_imp aux_sym_7073).trans f.sub_mem_ker_iff.symm
    have h₄ : aux_sym_297 (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1 / f'.ker.index := by
      rw [← aux_eq_lem_2512 hT _ x]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω => (and_iff_left_of_imp h_step_11368).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      aux_eq_lem_4167]
  ·
    rw [aux_sym_1069.aux_eq_zero_lem_86 fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (aux_sym_1069.aux_eq_zero_lem_86 h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (aux_sym_1069.aux_eq_zero_lem_86 h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (aux_sym_5181 ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf : f (T ω - k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf' : f' (T ω - k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω - k, hf.trans hc, hf'.trans hz, (aux_sym_7073 hf).trans ht⟩

end aux_sym_4249.AuxNs4096.AuxNs142
