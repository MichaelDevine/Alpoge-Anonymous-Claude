module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEq13
public import Proofs.Measure.MeasureIntegrableIntegralLe26
public import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
open aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem aux_iff_lem_847 (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ AuxStruct26.submoduleComapDef_6 A B (aux_sym_81 A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 := by
  have := (aux_lem_8555 A B h).choose_spec Unit S x
  rwa [aux_eq_lem_13057, aux_eq_lem_13057] at this
theorem aux_eq_lem_11287 (S : M.Sub Unit) : aux_sym_81 A B h Unit (S ⊓ A) = aux_sym_81 A B h Unit S := by
  refine le_antisymm ((aux_sym_81 A B h Unit).mono inf_le_left) (aux_sym_3130.1 fun x hx => ?_)
  rwa [aux_iff_lem_847, inf_assoc, inf_idem, ← aux_iff_lem_847 A B h]
theorem aux_eq_lem_9741 : aux_sym_81 A B h Unit ⊤ = ⊤ := by
  obtain ⟨S, hS⟩ := aux_surjective_lem_26 A B h Unit ⊤
  exact top_unique (hS ▸ (aux_sym_81 A B h Unit).mono le_top)
theorem aux_eq_lem_12516 : aux_sym_81 A B h Unit ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (by rw [aux_sym_3844.aux_eq_lem_4150, aux_lem_26527, bot_inf_eq, bot_inf_eq, sub_self])
theorem aux_eq_lem_6425 (x : M.F) (a : ℝ) : (aux_decl_647 A B h x).step a = aux_sym_81 A B h Unit (x.step a) := rfl
theorem aux_lem_14780 {x : M.F} {R : ℝ} (hx : x.AuxNs381 R) : (aux_decl_647 A B h x).AuxNs381 R :=
  ⟨fun a ha => by rw [aux_eq_lem_6425, hx.low a ha, aux_eq_lem_9741], fun a ha => by rw [aux_eq_lem_6425, hx.high a ha, aux_eq_lem_12516]⟩

end Res

section Chain
variable (C : M.AuxNs3039)

theorem aux_iff_lem_502 (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ AuxStruct26.submoduleComapDef_6 _ _ (C.auxDef_13070 Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 := by
  refine ((C.aux_iff_lem_1051 Unit).choose_spec.2.2 S x).trans ?_
  simp only [AuxStruct26.Sub.aux_eq_lem_16223]

def aux_decl_335 (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem aux_eq_lem_16004 {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    aux_sym_47 M.W (aux_decl_335 K j) y q = if q.2 = j then y () else 0 := by
  simp [aux_sym_9294, aux_decl_335, ite_smul]

theorem aux_iff_lem_1713 : ∃ ρ : ∀ j : Fin C.n, AuxNs368 (aux_sym_273 (C.c j.castSucc) ⊥ bot_le) C.aux_sym_8744, ∀ S H,
    C.auxDef_13070 Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (aux_sym_81 (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (aux_decl_335 K j) ≤ AuxStruct26.Sub.aux_decl_151 fun j : Fin C.n => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩
    refine AuxStruct26.Sub.aux_sym_46.2 fun k => ?_
    simp only [aux_eq_lem_16004]
    split_ifs with hk
    exacts [hk ▸ hy, Submodule.zero_mem _]
  choose ρ hρ using fun j => iff_of_matrix_lem_13 bot_le C.aux_le_lem_2759 (aux_decl_335 K j) (hA j) (by simp)
  refine ⟨ρ, fun S H => ⟨fun h j => le_trans (aux_sym_3130.1 fun x hx => ?_) h,
    fun h => aux_sym_3130.1 fun x hx => ?_⟩⟩
  · obtain ⟨y, hy, hx⟩ := (hρ j _ x).1 hx
    rw [aux_iff_lem_847, sup_bot_eq] at hy
    refine (aux_iff_lem_502 C S x).2 fun k => Submodule.mem_sup.2
      ⟨fun _ => aux_sym_47 M.W (aux_decl_335 K j) (fun u => y ((), u)) ((), k), ?_, _, AuxStruct26.Sub.aux_sym_46.1 hx k, ?_⟩
    · simp only [aux_eq_lem_16004]
      split_ifs with hk
      exacts [hk ▸ hy, Submodule.zero_mem _]
    · funext i
      simp
  · choose a ha b hb e using fun j => Submodule.mem_sup.1 ((aux_iff_lem_502 C S x).1 hx j)
    have sum : x = ∑ j, fun q => aux_sym_47 M.W (aux_decl_335 K j) (a j + b j) q.2 := by
      funext q
      simp [aux_eq_lem_16004, e]
    rw [sum]
    refine Submodule.sum_mem _ fun j _ => aux_sym_3130.2 (h j) ((hρ j _ _).2
      ⟨fun q => a j q.1, (aux_iff_lem_847 _ ⊥ bot_le S _).2 (Submodule.mem_sup_left (ha j)), ?_⟩)
    refine AuxStruct26.Sub.aux_sym_46.2 fun k => ?_
    simp only [Pi.sub_apply, aux_eq_lem_16004]
    split_ifs with hk
    · simpa [hk] using hb j
    · rw [sub_self]
      exact Submodule.zero_mem _
end Chain

end aux_sym_4249.aux_sym_10033
