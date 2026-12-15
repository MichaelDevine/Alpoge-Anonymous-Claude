import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

namespace CoreArithmeticNs2968

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64) (P : Place k K)
include hC

theorem core_arithmetic_eq_lem_18340 (e : ℕ) {y : K} (hy : P.suppSumProdDef e y) : P.suppSumProdDef 0 (y / P.polynomial_rings_exists_lem_18 ^ e) := by
  have p0 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  by_cases sumDef_200 : y = 0
  · subst sumDef_200
    simpa using P.matrix_linear_le_lem_2294 0
  · have h := (P.matrix_linear_iff_lem_570 sumDef_200).mp hy
    refine Or.inr ?_
    rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 sumDef_200 (pow_ne_zero _ p0), P.artin_galois_eq_lem_18 hC.val_eq_lem_308 p0, P.matrix_linear_exists_lem_1188 hC.val_fld_3306]
    linarith

theorem core_arithmetic_iff_lem_138 (e : ℕ) {y : K} (hy : P.suppSumProdDef e y) :
    (y ≠ 0 ∧ P.nat_deg_exists_lem y = e) ↔ P.val (y / P.polynomial_rings_exists_lem_18 ^ e) ≠ 0 := by
  have p0 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  by_cases sumDef_200 : y = 0
  · subst sumDef_200
    simp only [ne_eq, not_true_eq_false, false_and, zero_div, false_iff, not_not]
    exact (P.matrix_linear_iff_lem_4 hC (P.matrix_linear_le_lem_2294 0)).mpr (P.matrix_linear_le_lem_2294 1)
  · have z0 : y / P.polynomial_rings_exists_lem_18 ^ e ≠ 0 := div_ne_zero sumDef_200 (pow_ne_zero _ p0)
    rw [P.core_arithmetic_iff_lem_16 hC z0 (core_arithmetic_eq_lem_18340 hC P e hy), P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 sumDef_200 (pow_ne_zero _ p0),
      P.artin_galois_eq_lem_18 hC.val_eq_lem_308 p0, P.matrix_linear_exists_lem_1188 hC.val_fld_3306]
    constructor
    · rintro ⟨-, h⟩
      rw [h]
      ring
    · intro h
      exact ⟨sumDef_200, by linarith⟩

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, P.suppSumProdDef 0 (f i)) :
    P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (P.matrix_linear_iff_lem_4 hC (P.matrix_linear_le_lem_2294 0)).mpr (P.matrix_linear_le_lem_2294 1)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h j (Finset.mem_insert_self j s))
        (P.sum_mem_lem_1008 hC.artinGaloisDef_482 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem core_arithmetic_eq_lem_7892 (n : ℤ) (c : k) {y : K} (hy : P.suppSumProdDef n y) : P.suppSumProdDef n (algebraMap k K c * y) := by
  simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) hy

theorem core_arithmetic_eq_lem_10348 (c : k) {y : K} (hy : P.suppSumProdDef 0 y) : P.val (algebraMap k K c * y) = c * P.val y := by
  rw [P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) hy,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]

end CoreArithmeticNs2968

open CoreArithmeticNs2968 in
theorem core_arithmetic_eq_lem_2004 : CoreArithmeticNs2968 := by
  intro T hAv hb _ hW hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS Z IsConvexMeasureExistsPred82
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := hB.core_arithmetic_eq_lem_294
  have wr := hW L Ω F t hB X b S M hM.pre
  have li := hL L Ω F t hB hg X b S M hM hS 7
  have ex : ∀ γ : Z, ∃ w ∈ IsAbsExistsPred158 X b.1, MatrixLinearNs1664 γ.1 (convex_measure_eq_lem_128 X M 15 γ.1 w) ∧
      ∀ β ∈ S.convexMeasureDef_14, β ≠ γ.1 → β.2.suppSumProdDef 2 (convex_measure_eq_lem_128 X M 15 β w) := by
    rintro ⟨γ, hγ⟩
    obtain ⟨a, ha, core_arithmetic_eq_lem_15176⟩ := li.1 (by norm_num) γ
    obtain ⟨a', ha', h1, h2⟩ := li.2.2 (by norm_num) γ (IsConvexMeasureExistsPred82 γ hγ)
    exact ⟨_, ⟨a, ha, a', ha', rfl⟩, (wr.2 a ha a' ha' γ).1 core_arithmetic_eq_lem_15176 h1,
      fun β hβ coeff_ne_zero_of_val_lem => (wr.2 a ha a' ha' β).2 hβ (h2 β hβ coeff_ne_zero_of_val_lem)⟩
  choose w hw hs hn using ex
  have prime_val_lt_lem_8 : ∀ i β, w i * M.gen X β ^ 15 ∈ M.CoreArithmeticNs16 β := fun i β =>
    ((hb L Ω F t hB X b S M hM.pre 15).1 (w i)).mp (wr.1 _ (submodule_mem_lem_82 (hw i))).1 β
  let e : S.CoreArithmeticNs3758 → ℕ := fun j => if j ∈ S.convexMeasureDef_14 then 1 else 0
  have h_step_hyp_47096 : ∀ i j : Z, j.1.2.suppSumProdDef (e j.1) (convex_measure_eq_lem_128 X M 15 j.1 (w i)) := by
    intro i j
    by_cases hj : j.1 ∈ S.convexMeasureDef_14
    · simp only [e, hj, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        have h := (hs i).2
        simp only [hj, ↓reduceIte] at h
        exact Or.inr (by rw [h]; rfl)
      · exact Place.sum_mem_lem_1812 _ (by norm_num) (hn i j.1 hj fun h => hij (Subtype.ext h.symm))
    · simp only [e, hj, ↓reduceIte]
      exact (hM.value j.1 _ (prime_val_lt_lem_8 i j.1)).1
  have sh : ∀ (j : Z) (y : S.K j.1.1), j.1.2.suppSumProdDef (e j.1) y →
      (MatrixLinearNs1664 j.1 y ↔ j.1.2.val (y / j.1.2.polynomial_rings_exists_lem_18 ^ e j.1) ≠ 0) := by
    intro j y hy
    rw [← core_arithmetic_iff_lem_138 hC _ _ hy]
    unfold MatrixLinearNs1664
    by_cases hj : j.1 ∈ S.convexMeasureDef_14 <;> simp [e, hj]
  let m : Z → Z → L := fun i j => j.1.2.val (convex_measure_eq_lem_128 X M 15 j.1 (w i) / j.1.2.polynomial_rings_exists_lem_18 ^ e j.1)
  obtain ⟨l, hl⟩ := hAv L Z m fun i => (sh i _ (h_step_hyp_47096 i i)).mp (hs i)
  have subsetLogPrice : ∀ β : S.CoreArithmeticNs3758, convex_measure_eq_lem_128 X M 15 β (∑ i, algebraMap L Ω (l i) • w i) =
      ∑ i, algebraMap L (S.K β.1) (l i) * convex_measure_eq_lem_128 X M 15 β (w i) := by
    intro β
    have core_arithmetic_eq_lem_15176 : ∀ i, M.v β.1 (w i * M.gen X β ^ 15) ≤ 1 := fun i => (prime_val_lt_lem_8 i β).2.1
    unfold convex_measure_eq_lem_128
    rw [Finset.sum_mul, (hM.sum_eq_lem_1344 _ _ fun i _ => ?_).1]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, hM.core_arithmetic_eq_lem_22518 (b.artin_galois_exists_lem_4 _) (core_arithmetic_eq_lem_15176 i)]
    · rw [smul_mul_assoc, hM.core_arithmetic_le_lem_834]
      exact mul_le_one' (b.artin_galois_exists_lem_4 _) (core_arithmetic_eq_lem_15176 i)
  refine ⟨∑ i, algebraMap L Ω (l i) • w i,
    sum_mem_lem_1400 _ _ fun i _ => convex_measure_eq_of_zmod_lem_578 (b.artin_galois_exists_lem_4 _) (submodule_mem_lem_82 (hw i)), fun γ hγ => ?_, fun β hβ h_le_hyp_1136 => ?_⟩
  · let j : Z := ⟨γ, hγ⟩
    have hy : ∀ i, γ.2.suppSumProdDef (e γ) (algebraMap L (S.K γ.1) (l i) * convex_measure_eq_lem_128 X M 15 γ (w i)) := fun i =>
      core_arithmetic_eq_lem_7892 hC _ _ _ (h_step_hyp_47096 i j)
    rw [subsetLogPrice]
    refine (sh j _ (γ.2.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun i _ => hy i)).mpr ?_
    rw [Finset.sum_div, sum_mem_lem_4 hC _ _ _ fun i _ => core_arithmetic_eq_lem_18340 hC _ _ (hy i)]
    simp_rw [mul_div_assoc]
    rw [Finset.sum_congr rfl fun i _ => core_arithmetic_eq_lem_10348 hC _ (l i) (core_arithmetic_eq_lem_18340 hC _ _ (h_step_hyp_47096 i j))]
    exact hl j
  · rw [subsetLogPrice]
    refine β.2.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun i _ => core_arithmetic_eq_lem_7892 hC _ _ _ (hn i β hβ fun h => h_le_hyp_1136 ?_)
    rw [h]
    exact i.2

end Arithmetic2.Parshin.Loc
