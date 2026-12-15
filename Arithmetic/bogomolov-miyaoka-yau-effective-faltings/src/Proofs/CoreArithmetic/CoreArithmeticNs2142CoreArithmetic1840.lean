import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.CoreArithmeticNs2142

open CoreArithmeticNs3662
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

def coreArithmeticDef_1840 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : LinearRecurrenceNs64)
include L

theorem core_arithmetic_eq_zero_lem_272 (P : Place k K) {z : K} (hz : P.nat_deg_exists_lem z = 1) (j : ℤ) : P.mvpoly_poly_tot_deg_exists_lem z j 0 = 0 := by
  have h := L.val_fld_2580 k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem core_arithmetic_eq_lem_14788 (X : Frame k K) (P : Place k K) {z : K} (hz : P.nat_deg_exists_lem z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : ConvexMeasureNs256 d a) (f : K) (i : ℤ) :
    P.mvpoly_poly_tot_deg_exists_lem z i (coreArithmeticDef_1840 X a z f) = d (P.mvpoly_poly_tot_deg_exists_lem z i f) := by
  have hDz := X.matrix_linear_ne_zero_lem_434 L.val_fld_270 L.val_fld_2444 L.val_fld_2134 P hz
  have h_step_hyp_21172 : coreArithmeticDef_1840 X a z z = 0 := by
    simp only [coreArithmeticDef_1840, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, coreArithmeticDef_1840 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [coreArithmeticDef_1840, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.val_fld_568 k K P z (coreArithmeticDef_1840 X a z) d hz hlift
  rw [h f i, h_step_hyp_21172]
  rw [Finset.sum_eq_zero fun j _ => by rw [core_arithmetic_eq_zero_lem_272 L P hz, zero_mul, zero_mul], add_zero]

theorem core_arithmetic_prop_lem_3222 (X : Frame k K) (P : Place k K) {z : K} (hz : P.nat_deg_exists_lem z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : ConvexMeasureNs256 d a) {n : ℤ} {f : K}
    (hf : P.suppSumProdDef n f) : P.suppSumProdDef n (coreArithmeticDef_1840 X a z f) := by
  by_cases h0 : coreArithmeticDef_1840 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have coeff_ne_zero_of_val_lem := (L.val_fld_4136 k K P z _ hz h0).2
  rw [core_arithmetic_eq_lem_14788 L X P hz d a hl] at coeff_ne_zero_of_val_lem
  apply coeff_ne_zero_of_val_lem
  rcases hf with hf | hf
  · rw [hf, core_arithmetic_eq_zero_lem_272 L P hz, map_zero]
  · have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.val_fld_4136 k K P z f hz core_arithmetic_eq_zero_lem_46).1 _ (by omega), map_zero]

theorem core_arithmetic_eq_lem_22116 (X : Frame k K) (P : Place k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : ConvexMeasureNs256 d a) (hx : a X.x = 0) {c : k} (ht : P.suppSumProdDef (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.suppSumProdDef (-(2 * X.K P)) η) :
    X.tensor_liouville_le_lem_2 P (η * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = -(d c * X.tensor_liouville_le_lem_2 P η) := by
  have hz := P.matrix_linear_exists_lem_1188 L.val_fld_3306
  set z := P.polynomial_rings_exists_lem_18
  set q := a z / X.D z
  have h_finrank_le_hyp_130 : coreArithmeticDef_1840 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [coreArithmeticDef_1840, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := core_arithmetic_prop_lem_3222 L X P hz d a hl ht
  rw [h_finrank_le_hyp_130] at hg
  have mvpoly_poly_tot_deg_le_lem_206 : P.suppSumProdDef (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.matrix_linear_eq_lem_9004 L.val_eq_lem_308 (P.sum_mem_lem_1812 (by omega) (P.matrix_linear_le_lem_176 L.val_eq_lem_308 hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.val_fld_5768 k K X P _ _ 0).1, L.val_fld_6264 k K X P _ mvpoly_poly_tot_deg_le_lem_206,
    (L.val_fld_5768 k K X P η η (-d c)).2]
  ring

theorem core_arithmetic_eq_zero_lem_202 (X : Frame k K) (P : Place k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : ConvexMeasureNs256 d a) (hx : a X.x = 0) (hK : X.K P = -2) (h_step_hyp_30152 : P.suppSumProdDef (-1) X.x)
    {η : K} (hη : P.suppSumProdDef (-(2 * X.K P)) η) : X.tensor_liouville_le_lem_2 P (η * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = 0 := by
  have hz := P.matrix_linear_exists_lem_1188 L.val_fld_3306
  set z := P.polynomial_rings_exists_lem_18
  set q := a z / X.D z
  have h_finrank_le_hyp_130 : coreArithmeticDef_1840 X a z X.x = -q := by
    simp only [coreArithmeticDef_1840, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := core_arithmetic_prop_lem_3222 L X P hz d a hl h_step_hyp_30152
  rw [h_finrank_le_hyp_130] at hg
  have hq := P.matrix_linear_eq_lem_9004 L.val_eq_lem_308 hg
  rw [neg_neg] at hq
  have mvpoly_poly_tot_deg_le_lem_206 : P.suppSumProdDef (-(X.K P)) (η * q) := P.sum_mem_lem_1812 (by omega) (P.matrix_linear_le_lem_176 L.val_eq_lem_308 hη hq)
  rw [mul_div_assoc]
  exact L.val_fld_6264 k K X P _ mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.Parshin.Val.CoreArithmeticNs2142

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662
open scoped Classical

theorem core_arithmetic_eq_lem_25334 : IsArtinGaloisEqPred1276 := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨matrix_linear_mem_lem_1702, -, -, hfin, hy⟩ := hO k K X s b hb
  have h_mem_hyp_338 : ∀ P : Place k K, P.suppSumProdDef (-(2 * X.K P)) η := by
    intro P
    have h := (L.val_fld_2362 k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    matrix_linear_mem_lem_1702 (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have matrix_linear_exists_lem_288 : ∀ P : Place k K, X.tensor_liouville_le_lem_2 P (η * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) =
      ∑ i, if P.suppSumProdDef 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.tensor_liouville_le_lem_2 P η) else 0 := by
    intro P
    by_cases h0 : P.suppSumProdDef 0 X.x
    · have h1 : P.suppSumProdDef 1 (X.x - algebraMap k K (P.val X.x)) := L.val_fld_4816 k K P _ h0
      obtain ⟨-, -, witt_subspace_eq_lem_1574, h_val_ne_zero_hyp_18, h_step_hyp_4914⟩ := (hy P).2 _ h1
      have ht : P.suppSumProdDef (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [witt_subspace_eq_lem_1574]; omega)
      rw [CoreArithmeticNs2142.core_arithmetic_eq_lem_22116 L X P d a hl hx ht (h_mem_hyp_338 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [matrix_linear_eq_zero_lem_1390, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun IsSumExistsPred28 => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← matrix_linear_eq_zero_lem_1390]
            exact fun h => hj (hb.inj h)
          have h_deriv_hyp_28 := h_step_hyp_4914 (b j) hbj
          rcases IsSumExistsPred28 with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := h_val_ne_zero_hyp_18 hc
        have hr : X.tensor_liouville_le_lem_2 P η = 0 := L.val_fld_6264 k K X P η (by simpa [hK0] using h_mem_hyp_338 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have h_step_hyp_59630 := ((hy P).1 h0)
      have hx0 : P.nat_deg_exists_lem X.x = -1 := by simpa using h_step_hyp_59630.2 0
      rw [CoreArithmeticNs2142.core_arithmetic_eq_zero_lem_202 L X P d a hl hx h_step_hyp_59630.1 (Or.inr hx0.ge) (h_mem_hyp_338 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : Place k K =>
      if P.suppSumProdDef 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.tensor_liouville_le_lem_2 P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold sumDef_80
  rw [finsum_congr matrix_linear_exists_lem_288, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold matrixLinearDef_666
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end Arithmetic2.Parshin.Val
