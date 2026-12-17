module
public import Proofs.Submodule.SubmoduleZmodPrime7
public import Proofs.Topology.PrimeTendstoEventuallyEq2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] (g : aux_sym_2902 p m)

abbrev aux_sym_3472 : aux_sym_10453 p m := .span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}
theorem aux_lem_16936 : (aux_sym_3472 g).FG := by rw [aux_sym_3472, aux_eq_lem_10597]; exact aux_lem_22331 g _
theorem aux_lem_18769 : IsCompl (aux_sym_3472 g) (aux_sym_3399 g 2) := by
  rw [aux_sym_3472, aux_eq_lem_10597]; convert aux_lem_16588 g 2 using 2; ext i; fin_cases i <;> rfl
theorem aux_eq_lem_1509 : auxDef_5109 (aux_sym_3472 g) ⊥ = 2 * m + 2 := by
  rw [aux_sym_3472, aux_eq_lem_10597, sum_eq_lem_775 (by simp [Fin.forall_fin_two])]; simp; ring
omit [Fact p.Prime] in
theorem le_of_zmod_lem_3 (s : ZMod (p ^ (m + 1))) :
    (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) ≤ aux_sym_3472 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 <| add_mem (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
omit [Fact p.Prime] in
theorem aux_le_lem_595 (s) : submoduleZmodDef g s ≤ aux_sym_3472 g := by
  refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩)
  · exact (Submodule.span_singleton_le_iff_mem _ _).1 (le_of_zmod_lem_3 g s)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem aux_lem_28123 (s) : (submoduleZmodDef g s).FG := let ⟨g', _, _, e⟩ := aux_ne_zero_lem_1008 g s; e ▸ aux_lem_22331 g' _
theorem aux_eq_lem_10564 (s) : auxDef_5109 (submoduleZmodDef g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := aux_ne_zero_lem_1008 g s
  rw [e, sum_eq_lem_775 (by simp [Fin.forall_fin_two])]; simp; ring
theorem aux_lem_3289 (s : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1}) (hyp g 0) := by
  obtain ⟨g', zero, off, -⟩ := aux_ne_zero_lem_1008 g s
  have e : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => off l hl)
  rw [← zero, ← e]; exact aux_lem_18701 g' 0
omit [Fact p.Prime] in
theorem aux_le_lem_6978 : aux_sym_3399 g 2 ≤ hyp g 0 :=
  Submodule.span_mono <| Set.image_mono fun l (hl : 2 ≤ l) =>
    Set.mem_compl_singleton_iff.2 (by omega)
theorem aux_lem_24576 : Codisjoint (hyp g 0) (aux_sym_3472 g) :=
  (Codisjoint.mono_right (aux_le_lem_6978 g) (aux_lem_18769 g).codisjoint).symm
theorem aux_eq_lem_715 : hyp g 0 ⊓ aux_sym_3472 g = .span _ {aux_sym_1256.aux_sym_53 g 1} := by
  have le : (.span _ {aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) ≤ hyp g 0 :=
    Submodule.span_mono (by rintro _ rfl; exact ⟨1, one_ne_zero, rfl⟩)
  rw [aux_sym_3472, Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    (aux_lem_18701 g 0).inf_eq_bot, sup_bot_eq]

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ)
include h
theorem aux_eq_lem_9850 (s) : aux_sym_2804 (ζ (aux_sym_3472 g) ⊞₂ ζ (submoduleZmodDef g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [aux_eq_lem_15214, h.aux_eq_lem_13490 (aux_lem_16936 g), h.aux_eq_lem_13490 (aux_lem_28123 g s), h.fld_1128 _ _ (aux_lem_16936 g)
    (aux_lem_28123 g s), inf_eq_right.2 (aux_le_lem_595 g s), aux_eq_lem_1509, aux_eq_lem_10564]; ring
theorem aux_eq_lem_668 : ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}) = ζ (hyp g 0) ⊞₂ ζ (aux_sym_3472 g) := by
  rw [h.aux_eq_lem_8211 (.inr (aux_lem_33376 g 0)) (.inl (aux_lem_16936 g)) (aux_lem_24576 g),
    aux_eq_lem_715]
theorem aux_lem_24377 : aux_sym_6440.aux_sym_9799 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) :=
  h.aux_sym_2786 (.inl (aux_lem_16936 g)) (.inr (aux_lem_27310 g 2)) (aux_lem_18769 g)
theorem aux_lem_30319 (s : ZMod (p ^ (m + 1))) :
    aux_sym_6440.aux_sym_9799 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1})) (ζ (hyp g 0)) :=
  h.aux_sym_2786 (.inl (Submodule.fg_span_singleton _)) (.inr (aux_lem_33376 g 0)) (aux_lem_3289 g s)
theorem aux_lem_4212 {N : aux_sym_10453 p m} (le : N ≤ aux_sym_3472 g) :
    aux_sym_6440.AuxNs5301 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) (ζ N) :=
  h.aux_lem_31647 (aux_lem_16936 g) (aux_lem_27310 g 2) (aux_lem_18769 g) (.inl (aux_lem_31501 (aux_lem_16936 g) le))
    (.inl le)
theorem aux_lem_1183 : aux_sym_6440.AuxNs5301 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) (ζ (hyp g 0)) :=
  h.aux_lem_2964 (aux_lem_16936 g) (aux_lem_27310 g 2) (aux_lem_18769 g) (.inr (aux_lem_33376 g 0))
    (.inr (aux_le_lem_6978 g))
theorem aux_le_lem_6869 :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1))
      (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [aux_eq_lem_668 g h, ← aux_eq_lem_9850 g h 1]
  refine pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_4687 (aux_lem_24377 g h)
    (aux_lem_4212 g h (Submodule.span_mono (by simp))) (aux_lem_4212 g h (aux_le_lem_595 g 1))
    (aux_lem_1183 g h) ?_) 2
  simpa using aux_lem_30319 g h 0
theorem aux_le_lem_6398 :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1}))
      (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤ (8 * m + 5) * κ := by
  rw [aux_eq_lem_668 g h, ← aux_eq_lem_9850 g h 0]
  refine pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_6730 (aux_lem_24377 g h)
    (aux_lem_4212 g h (aux_le_lem_595 g 0)) (aux_lem_4212 g h ?_) (aux_lem_1183 g h) ?_) 2
  · simpa using le_of_zmod_lem_3 g 1
  · simpa using aux_lem_30319 g h 1
end aux_sym_4249.AuxNs4096.AuxNs2241
