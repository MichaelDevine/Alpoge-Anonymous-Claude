module
public import Proofs.Submodule.SubmodulePrimeFilter
public import Proofs.Topology.PrimeTendstoNhdsEq3

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2241
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime] (g : aux_sym_2902 p m)

abbrev aux_sym_3472 : aux_sym_10453 p m := .span _ {aux_sym_1256.aux_sym_53 g 0, aux_sym_1256.aux_sym_53 g 1}

theorem aux_lem_16936 : (aux_sym_3472 g).FG := by
  rw [aux_sym_3472, aux_eq_lem_10597]
  exact aux_lem_22331 g _
theorem aux_lem_18769 : IsCompl (aux_sym_3472 g) (aux_sym_3399 g 2) := by
  convert aux_lem_16588 g 2 using 1
  rw [aux_sym_3472, aux_eq_lem_10597]
  exact congrArg (aux_decl_431 g) (funext fun l => by fin_cases l <;> rfl)
theorem aux_eq_lem_1509 : auxDef_5109 (aux_sym_3472 g) ⊥ = 2 * m + 2 := by
  rw [aux_sym_3472, aux_eq_lem_10597, sum_eq_lem_775 (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem le_of_zmod_lem_3 (s : ZMod (p ^ (m + 1))) : (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) ≤ aux_sym_3472 g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem aux_le_lem_595 (s) : submoduleZmodDef g s ≤ aux_sym_3472 g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem aux_lem_28123 (s) : (submoduleZmodDef g s).FG := aux_lem_31501 (aux_lem_16936 g) (aux_le_lem_595 g s)
theorem aux_eq_lem_10564 (s) : auxDef_5109 (submoduleZmodDef g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := aux_ne_zero_lem_1008 g s
  rw [e, sum_eq_lem_775 (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem aux_lem_3289 (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := aux_ne_zero_lem_1008 g s
  have aux_sym_1626 : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ aux_sym_1626 ▸ aux_lem_18701 g' 0
omit [Fact p.Prime] in
theorem aux_le_lem_6978 : aux_sym_3399 g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem aux_lem_24576 : Codisjoint (hyp g 0) (aux_sym_3472 g) :=
  (aux_lem_18701 g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem aux_eq_lem_715 : hyp g 0 ⊓ aux_sym_3472 g = .span _ {aux_sym_1256.aux_sym_53 g 1} := by
  have le : (.span _ {aux_sym_1256.aux_sym_53 g 1} : aux_sym_10453 p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [aux_sym_3472, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (aux_lem_18701 g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {ζ : aux_sym_10453 p m → M.F} (h : AuxStruct90 m κ ζ)
include h

theorem aux_eq_lem_9850 (s) : aux_sym_2804 (ζ (aux_sym_3472 g) ⊞₂ ζ (submoduleZmodDef g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [aux_eq_lem_15214, h.aux_eq_lem_13490 (aux_lem_16936 g), h.aux_eq_lem_13490 (aux_lem_28123 g s), h.fld_1128 _ _ (aux_lem_16936 g) (aux_lem_28123 g s),
    inf_eq_right.2 (aux_le_lem_595 g s), aux_eq_lem_1509, aux_eq_lem_10564]
  ring
theorem aux_eq_lem_668 : ζ (.span _ {aux_sym_1256.aux_sym_53 g 1}) = ζ (hyp g 0) ⊞₂ ζ (aux_sym_3472 g) := by
  rw [h.aux_eq_lem_8211 (.inr (aux_lem_33376 g 0)) (.inl (aux_lem_16936 g)) (aux_lem_24576 g), aux_eq_lem_715]
theorem aux_lem_24377 : aux_sym_6440.aux_sym_9799 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) :=
  h.aux_sym_2786 (.inl (aux_lem_16936 g)) (.inr (aux_lem_27310 g 2)) (aux_lem_18769 g)
theorem aux_lem_30319 (s : ZMod (p ^ (m + 1))) : aux_sym_6440.aux_sym_9799 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + s • aux_sym_1256.aux_sym_53 g 1})) (ζ (hyp g 0)) :=
  h.aux_sym_2786 (.inl (Submodule.fg_span_singleton _)) (.inr (aux_lem_33376 g 0)) (aux_lem_3289 g s)
theorem aux_lem_4212 {N : aux_sym_10453 p m} (le : N ≤ aux_sym_3472 g) : aux_sym_6440.AuxNs5301 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) (ζ N) :=
  h.aux_lem_31647 (aux_lem_16936 g) (aux_lem_27310 g 2) (aux_lem_18769 g) (.inl (aux_lem_31501 (aux_lem_16936 g) le)) (.inl le)
theorem aux_lem_1183 : aux_sym_6440.AuxNs5301 (ζ (aux_sym_3472 g)) (ζ (aux_sym_3399 g 2)) (ζ (hyp g 0)) :=
  h.aux_lem_2964 (aux_lem_16936 g) (aux_lem_27310 g 2) (aux_lem_18769 g) (.inr (aux_lem_33376 g 0)) (.inr (aux_le_lem_6978 g))

theorem aux_le_lem_6869 :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0})) (ζ (submoduleZmodDef g 1)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have aux_sym_2786 := aux_lem_30319 g h 0
  have aux_sym_10934 := aux_lem_4212 g h (le_of_zmod_lem_3 g 0)
  rw [zero_smul, add_zero] at aux_sym_2786 aux_sym_10934
  rw [aux_eq_lem_668 g h, ← aux_eq_lem_9850 g h 1]
  exact pow_le_pow_left₀ (aux_sym_6881 _)
    (aux_le_lem_4687 (aux_lem_24377 g h) aux_sym_10934 (aux_lem_4212 g h (aux_le_lem_595 g 1)) (aux_lem_1183 g h) aux_sym_2786) 2

theorem aux_le_lem_6398 :
    aux_sym_2804 (aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (ζ (submoduleZmodDef g 0)) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 0 + aux_sym_1256.aux_sym_53 g 1})) (ζ (.span _ {aux_sym_1256.aux_sym_53 g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have aux_sym_2786 := aux_lem_30319 g h 1
  have aux_sym_10934 := aux_lem_4212 g h (le_of_zmod_lem_3 g 1)
  rw [one_smul] at aux_sym_2786 aux_sym_10934
  rw [aux_eq_lem_668 g h, ← aux_eq_lem_9850 g h 0]
  exact pow_le_pow_left₀ (aux_sym_6881 _)
    (aux_le_lem_6730 (aux_lem_24377 g h) (aux_lem_4212 g h (aux_le_lem_595 g 0)) aux_sym_10934 (aux_lem_1183 g h) aux_sym_2786) 2

end aux_sym_4249.AuxNs4096.AuxNs2241
