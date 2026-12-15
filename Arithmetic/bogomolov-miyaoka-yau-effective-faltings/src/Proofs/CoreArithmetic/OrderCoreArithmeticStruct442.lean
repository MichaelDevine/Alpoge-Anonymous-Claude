import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Filter Equiv

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private abbrev CoreArithmeticStruct442 (d j : ℕ) : Type := {l : List (Fin d) // PolynomialRingsNs6 l ∧ l.length ≤ j}

private lemma core_arithmetic_eq_lem_15740 (d j : ℕ) : Finite (CoreArithmeticStruct442 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | PolynomialRingsNs6 l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def IsCoreArithmeticLePred338 (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma core_arithmetic_le_lem_5660 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : PolynomialRingsNs6 l ∧ l.length ≤ j) :
    PolynomialRingsNs6 (IsCoreArithmeticLePred338 j i l) ∧ (IsCoreArithmeticLePred338 j i l).length ≤ j := by
  unfold IsCoreArithmeticLePred338
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy h_lt_hyp_560
    subst h_lt_hyp_560
    exact h1 hy
  · exact h

private lemma core_arithmetic_eq_lem_21728 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : PolynomialRingsNs6 l ∧ l.length ≤ j) :
    IsCoreArithmeticLePred338 j i (IsCoreArithmeticLePred338 j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [IsCoreArithmeticLePred338, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [IsCoreArithmeticLePred338, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [IsCoreArithmeticLePred338, ha, hj]

private def coreArithmeticDef_2658 (j : ℕ) (i : Fin d) : Perm (CoreArithmeticStruct442 d j) :=
  Function.Involutive.toPerm (fun l => ⟨IsCoreArithmeticLePred338 j i l.1, core_arithmetic_le_lem_5660 i l.2⟩)
    fun l => Subtype.ext (core_arithmetic_eq_lem_21728 i l.2)

private def coreArithmeticDef_1820 (d j : ℕ) : CoreArithmeticNs212 d →* Perm (CoreArithmeticStruct442 d j) :=
  PresentedGroup.toGroup (f := coreArithmeticDef_2658 j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [coreArithmeticDef_2658]
    exact Subtype.ext (core_arithmetic_eq_lem_21728 i l.2))

private lemma core_arithmetic_eq_lem_22330 (j : ℕ) (i : Fin d) : coreArithmeticDef_1820 d j (gen i) = coreArithmeticDef_2658 j i :=
  PresentedGroup.toGroup.of _

private lemma matrix_linear_prop_lem_332 (a : Fin d) (w : List (Fin d)) : abs_sum_exists_of_deg_lem (a :: w) = gen a * abs_sum_exists_of_deg_lem w := by
  simp [abs_sum_exists_of_deg_lem]

private def IsAbsLePred16 (d j : ℕ) : CoreArithmeticStruct442 d j := ⟨[], by simp [PolynomialRingsNs6], by simp⟩

private lemma core_arithmetic_lt_of_abs_lem_2 {j : ℕ} :
    ∀ w : List (Fin d), PolynomialRingsNs6 w → w.length ≤ j → (coreArithmeticDef_1820 d j (abs_sum_exists_of_deg_lem w) (IsAbsLePred16 d j)).1 = w
  | [], _, _ => by simp [abs_sum_exists_of_deg_lem, IsAbsLePred16]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := core_arithmetic_lt_of_abs_lem_2 w hw.tail hlen.le
    rw [matrix_linear_prop_lem_332, map_mul, Perm.mul_apply, core_arithmetic_eq_lem_22330]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [coreArithmeticDef_2658, Function.Involutive.coe_toPerm, IsCoreArithmeticLePred338, ih]
    simp [hhead, hlen]

private lemma core_arithmetic_eq_lem_21582 (L : Type) [Finite L] : Finite (CoreArithmeticNs212 d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def coreArithmeticDef_1190 (L : Type) : MulAut (CoreArithmeticNs212 d) →* Perm (CoreArithmeticNs212 d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem core_arithmetic_eq_lem_6148 : IsCoreArithmeticEqPred2982 := by
  intro submodule_le_lem_172 d
  refine ⟨fun j => (coreArithmeticDef_1190 (d := d) (CoreArithmeticStruct442 d j)).ker, fun j => ?_, ?_⟩
  · have := core_arithmetic_eq_lem_15740 d j
    have := core_arithmetic_eq_lem_21582 (d := d) (CoreArithmeticStruct442 d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, h_step_hyp_20044⟩, -⟩ := submodule_le_lem_172 d (g⁻¹ * φ g)
  have coeff_ne_zero_of_val_lem : w ≠ [] := by
    rintro rfl
    rw [abs_sum_exists_of_deg_lem, List.map_nil, List.prod_nil] at h_step_hyp_20044
    exact hg (inv_mul_eq_one.1 h_step_hyp_20044.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => coeff_ne_zero_of_val_lem ?_⟩
  have hfix : (coreArithmeticDef_1820 d j).comp φ.symm.toMonoidHom = coreArithmeticDef_1820 d j :=
    congrArg (· (coreArithmeticDef_1820 d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : coreArithmeticDef_1820 d j (φ g) = coreArithmeticDef_1820 d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := core_arithmetic_lt_of_abs_lem_2 w hw hj
  rw [h_step_hyp_20044, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end Arithmetic2.MilnorWood.Order
