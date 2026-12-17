module
public import Proofs.Derivation.DerivationMvpolyMatrixEq7

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open MvPolynomial aux_sym_4157

variable {k : ℕ}

noncomputable def prodDef_75 (i : Fin (k + 2)) : mvpolyLocalizationDef_6 k :=
  mvpolyAlgHomDef_12 k i / ∏ j, mvpolyAlgHomDef_12 k j

theorem aux_mem_lem_2109 (b i : Fin (k + 2)) :
    mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b ∈ (finsetDef_20 k).aux_sym_7565 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem aux_lem_26316 {b : Fin (k + 2)} {q : PrimeSpectrum ((finsetDef_20 k).aux_sym_7565 b)}
    {y : mvpolyLocalizationDef_6 k} (h : y ∈ (finsetDef_20 k).aux_sym_7565 b) : (finsetDef_20 k).AuxNs2595 b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : mvpolyLocalizationDef_6 k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem prod_mem_lem_13 (b a l : Fin (k + 2)) :
    (∏ i, mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) * (mvpolyAlgHomDef_12 k a / mvpolyAlgHomDef_12 k l) ∈
      (finsetDef_20 k).aux_sym_7565 b := by
  have hl := aux_ne_zero_lem_79 k l
  have hb := aux_ne_zero_lem_79 k b
  have h : (∏ i, mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) * (mvpolyAlgHomDef_12 k a / mvpolyAlgHomDef_12 k l) =
      (mvpolyAlgHomDef_12 k a / mvpolyAlgHomDef_12 k b) *
        ∏ i ∈ Finset.univ.erase l, mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (aux_mem_lem_2109 b a) (Subalgebra.prod_mem _ fun i _ => aux_mem_lem_2109 b i)

theorem aux_mem_lem_529 {b : Fin (k + 2)} {y z : mvpolyLocalizationDef_6 k} (h : y * z ∈ (finsetDef_20 k).aux_sym_7565 b) :
    y ^ 1 * z ∈ (finsetDef_20 k).aux_sym_7565 b := by
  rwa [pow_one]

theorem aux_mem_lem_220 {b : Fin (k + 2)} {y z w : mvpolyLocalizationDef_6 k}
    (h : y * (w / z) ∈ (finsetDef_20 k).aux_sym_7565 b) : y ^ 1 * (z / w)⁻¹ ∈ (finsetDef_20 k).aux_sym_7565 b := by
  rwa [pow_one, inv_div]

theorem aux_lem_9613 (b : Fin (k + 2)) (q : PrimeSpectrum ((finsetDef_20 k).aux_sym_7565 b)) (a l : Fin (k + 2)) :
    (finsetDef_20 k).aevalDef_2 b q (mvpolyAlgHomDef_12 k a / mvpolyAlgHomDef_12 k l) := by
  have hg : ∀ j : Fin (finsetDef_20 k).r,
      @Eq (mvpolyLocalizationDef_6 k) (aeval (fun i => (finsetDef_20 k).x i / (finsetDef_20 k).x b) ((finsetDef_20 k).g j))
        (∏ i, mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) := by
    intro j
    change aeval (fun i => mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) (mvpolyProdDef_10 k) = _
    simp [mvpolyProdDef_10]
  refine ⟨div_ne_zero (aux_ne_zero_lem_79 k a) (aux_ne_zero_lem_79 k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply aux_lem_26316
    rw [hg]
    exact aux_mem_lem_529 (prod_mem_lem_13 b a l)
  · apply aux_lem_26316
    rw [hg]
    exact aux_mem_lem_220 (prod_mem_lem_13 b l a)

noncomputable def auxDef_1448 (o : Fin (k + 2)) : mvpolyLocalizationDef_6 k := (finsetDef_20 k).aux_sym_10671 (auxDef_4251 k o)

theorem prod_eq_lem_28 (o : Fin (k + 2)) :
    auxDef_1448 o = auxDef_1589 k o * mvpolyAlgHomDef_12 k o / ∏ i, mvpolyAlgHomDef_12 k i :=
  prod_lem_65 o

noncomputable def auxDef_5236 (i b o : Fin (k + 2)) : mvpolyLocalizationDef_6 k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b)
    else mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b

theorem sum_eq_lem_650 (i b : Fin (k + 2)) :
    prodDef_75 i = ∑ o : Fin (k + 2), auxDef_5236 i b o * auxDef_1448 o := by
  have hP : ∏ j, mvpolyAlgHomDef_12 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => aux_ne_zero_lem_79 k j
  have hb := aux_ne_zero_lem_79 k b
  simp only [prod_eq_lem_28, prodDef_75, auxDef_5236]
  have h_step_12338 : ∀ o : Fin (k + 2), (if o = b then (0 : mvpolyLocalizationDef_6 k) else
      if o = Fin.last (k + 1) then -(mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b)
        else mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) *
        (auxDef_1589 k o * mvpolyAlgHomDef_12 k o / ∏ j, mvpolyAlgHomDef_12 k j) =
      -(mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) * mvpolyAlgHomDef_12 k o / ∏ j, mvpolyAlgHomDef_12 k j -
        if o = b then -(mvpolyAlgHomDef_12 k i / mvpolyAlgHomDef_12 k b) * mvpolyAlgHomDef_12 k o /
          ∏ j, mvpolyAlgHomDef_12 k j else 0 := by
    intro o
    unfold auxDef_1589
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => h_step_12338 o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, sum_eq_zero_lem_21]
  field_simp
  ring

theorem sum_prod_lem_28 (i b : Fin (k + 2)) :
    prodDef_75 i / mvpolyAlgHomDef_12 k b ^ 0 =
      ∑ o : Fin (k + 2), auxDef_5236 i b o * ∏ _e : Fin 1, auxDef_1448 o := by
  rw [pow_zero, div_one, sum_eq_lem_650 i b]
  simp

theorem aux_lem_13542 (i : Fin (k + 2)) :
    (finsetDef_20 k).prodDef_20 1 0 (prodDef_75 i) := by
  intro b q
  refine ⟨k + 2, auxDef_5236 i b, fun o _ => auxDef_4251 k o, ?_, ?_, ?_⟩
  · intro o
    apply aux_lem_26316
    unfold auxDef_5236
    split_ifs
    · exact zero_mem _
    · exact neg_mem (aux_mem_lem_2109 b i)
    · exact aux_mem_lem_2109 b i
  · intro o _ j
    exact aux_lem_9613 b q _ _
  · exact sum_prod_lem_28 i b

end aux_sym_5167.V.AuxNs1561
