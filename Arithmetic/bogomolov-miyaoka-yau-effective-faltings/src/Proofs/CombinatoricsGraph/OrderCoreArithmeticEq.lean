import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private theorem core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = (1 : CoreArithmeticNs212 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = (gen i : CoreArithmeticNs212 d) :=
  inv_eq_of_mul_eq_one_right (core_arithmetic_eq_lem_5416 i)

private theorem matrix_linear_prop_lem_332 (a : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (a :: l) = gen a * abs_sum_exists_of_deg_lem l := by
  simp [abs_sum_exists_of_deg_lem]

private def IsCoreArithmeticLePred338 (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem core_arithmetic_eq_lem_21728 (a : Fin d) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) :
    IsCoreArithmeticLePred338 a (IsCoreArithmeticLePred338 a l) = l := by
  match l, hl with
  | [], _ => simp [IsCoreArithmeticLePred338]
  | b :: [], _ => by_cases h : b = a <;> simp [IsCoreArithmeticLePred338, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [IsCoreArithmeticLePred338, Ne.symm hbc]
    · simp [IsCoreArithmeticLePred338, h]

private theorem abs_eq_lem_1042 (a : Fin d) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) : PolynomialRingsNs6 (IsCoreArithmeticLePred338 a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [IsCoreArithmeticLePred338]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem abs_eq_lem_1256 (a : Fin d) (l : List (Fin d)) : abs_sum_exists_of_deg_lem (IsCoreArithmeticLePred338 a l) = gen a * abs_sum_exists_of_deg_lem l := by
  match l with
  | [] => simp [IsCoreArithmeticLePred338, abs_sum_exists_of_deg_lem]
  | b :: l =>
    simp only [IsCoreArithmeticLePred338]
    split_ifs with h
    · subst h
      rw [matrix_linear_prop_lem_332, ← mul_assoc, core_arithmetic_eq_lem_5416, one_mul]
    · rw [matrix_linear_prop_lem_332]

private def coreArithmeticDef_2658 (a : Fin d) : Equiv.Perm {l : List (Fin d) // PolynomialRingsNs6 l} where
  toFun l := ⟨IsCoreArithmeticLePred338 a l.1, abs_eq_lem_1042 a l.2⟩
  invFun l := ⟨IsCoreArithmeticLePred338 a l.1, abs_eq_lem_1042 a l.2⟩
  left_inv l := Subtype.ext (core_arithmetic_eq_lem_21728 a l.2)
  right_inv l := Subtype.ext (core_arithmetic_eq_lem_21728 a l.2)

private def coreArithmeticDef_1820 : CoreArithmeticNs212 d →* Equiv.Perm {l : List (Fin d) // PolynomialRingsNs6 l} :=
  PresentedGroup.toGroup (f := coreArithmeticDef_2658) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [coreArithmeticDef_2658, core_arithmetic_eq_lem_21728 i l.2])

private theorem core_arithmetic_eq_lem_22330 (a : Fin d) (l : {l : List (Fin d) // PolynomialRingsNs6 l}) :
    (coreArithmeticDef_1820 (gen a) l).1 = IsCoreArithmeticLePred338 a l.1 := by
  simp [coreArithmeticDef_1820, gen, coreArithmeticDef_2658]

private theorem core_arithmetic_lt_of_abs_lem_2 {l : List (Fin d)} (hl : PolynomialRingsNs6 l) :
    (coreArithmeticDef_1820 (abs_sum_exists_of_deg_lem l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons a l ih =>
    have hl' : PolynomialRingsNs6 l := (List.isChain_cons.1 hl).2
    rw [matrix_linear_prop_lem_332, map_mul, Equiv.Perm.mul_apply, core_arithmetic_eq_lem_22330, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [IsCoreArithmeticLePred338, Ne.symm hab]

private theorem combinatorics_graph_mem_lem_382 (g : CoreArithmeticNs212 d) : abs_sum_exists_of_deg_lem (coreArithmeticDef_1820 g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [abs_sum_exists_of_deg_lem]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [core_arithmetic_eq_lem_22330 i, abs_eq_lem_1256, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [core_arithmetic_eq_lem_11158 i, map_mul, Equiv.Perm.mul_apply, core_arithmetic_eq_lem_22330 i, abs_eq_lem_1256, ih]

theorem combinatorics_graph_eq_lem_882 : DyadicSignedPlaquetteExpansion := by
  intro d g
  refine ⟨(coreArithmeticDef_1820 g ⟨[], List.isChain_nil⟩).1, ⟨(coreArithmeticDef_1820 g _).2, combinatorics_graph_mem_lem_382 g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (core_arithmetic_lt_of_abs_lem_2 hl).symm

end Arithmetic2.MilnorWood.Order
