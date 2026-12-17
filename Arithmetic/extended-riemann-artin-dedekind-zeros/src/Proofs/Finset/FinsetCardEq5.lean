module
public import Proofs.General.AuxModule58

@[expose] public section
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs142
open aux_sym_1256 aux_sym_1069
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup Θ] {T : aux_sym_1797 → A}

theorem aux_eq_lem_2512 (hT : AuxNs2909 T) (K : AddSubgroup A) (x : A) :
    aux_sym_297 (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have hc : (Finset.univ.filter (· - x ∈ K)).card = Nat.card K := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    exact Finset.card_nbij' (· - x) (· + x) (fun a ha => by simpa using ha)
      (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [aux_sym_1069.aux_eq_lem_2616 hT (· - x ∈ K), aux_sym_10343.aux_sym_297, hc, Fintype.card_eq_nat_card,
    ← K.card_mul_index, Nat.cast_mul, ← div_div, div_self hK]

omit [Fintype A] in
theorem aux_eq_lem_4167 (K K' : AddSubgroup A) :
    (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_left : K ⊓ K' ≤ K), AddSubgroup.inf_relIndex_left,
    ← AddSubgroup.relIndex_mul_index (le_sup_right : K' ≤ K ⊔ K'),
    AddSubgroup.relIndex_sup_right]
  ring

theorem aux_lem_10030 (hT : AuxNs2909 T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ)
    (aux_sym_5181 : e.ker = f.ker ⊔ f'.ker) : AuxNs6388 (f ∘ T) (f' ∘ T) (e ∘ T) := by
  have hle : f.ker ≤ e.ker := aux_sym_5181 ▸ le_sup_left
  have hle' : f'.ker ≤ e.ker := aux_sym_5181 ▸ le_sup_right
  refine ⟨hT.1.comp _, hT.1.comp _, hT.1.comp _, fun c z t => ?_⟩
  simp only [Function.comp_apply]
  by_cases h : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := h
    simp only [← AddMonoidHom.sub_mem_ker_iff, ← AddSubgroup.mem_inf, inf_eq_left.2 hle,
      inf_eq_left.2 hle', aux_eq_lem_2512 hT, one_div_mul_one_div, ← Nat.cast_mul]
    rw [aux_sym_5181, aux_eq_lem_4167]
  · rw [aux_eq_zero_lem_86 fun ω hω => h ⟨T ω, hω⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! aux_sym_8036
    obtain ⟨ω, rfl, rfl⟩ : ∃ ω, f (T ω) = c ∧ e (T ω) = t :=
      not_forall_not.1 fun h0 => aux_sym_8036.1 (aux_eq_zero_lem_86 h0)
    obtain ⟨ω', rfl, he⟩ : ∃ ω', f' (T ω') = z ∧ e (T ω') = e (T ω) :=
      not_forall_not.1 fun h0 => aux_sym_8036.2 (aux_eq_zero_lem_86 h0)
    obtain ⟨k, hk, k', hk', h_step_3248⟩ :=
      AddSubgroup.mem_sup.1 (aux_sym_5181 ▸ e.sub_mem_ker_iff.2 he : T ω' - T ω ∈ _)
    refine h ⟨T ω' - k', ?_, ?_, by rw [map_sub, hle' hk', sub_zero, he]⟩ <;>
      rw [← AddMonoidHom.sub_mem_ker_iff]
    · rwa [sub_right_comm, ← h_step_3248, add_sub_cancel_right]
    · simpa using hk'

end aux_sym_4249.AuxNs4096.AuxNs142
