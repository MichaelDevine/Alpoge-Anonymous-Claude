import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.ArtinGaloisNs3118

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem poly_prod_eq_lem_6 (X : Frame k K) {s : ℕ} (b : Fin s → k) :
    aeval X.x (∏ j, (Polynomial.X - C (b j))) = derivDef_8 X b := by
  simp [derivDef_8, map_prod]

variable [MatrixLinearNs232 k K]

theorem artin_galois_prop_lem_832 (hC : LinearRecurrenceNs64) (X : Frame k K) {η : K} (hη : η ∈ X.R 2 0) (y : Place k K) :
    y.suppSumProdDef (-(2 * X.K y)) η := by
  have h := (hC.val_fld_2362 k K _ η).mp hη y
  simpa [Frame.R] using h

theorem prod_mem_lem_340 (hC : LinearRecurrenceNs64) (y : Place k K) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, y.suppSumProdDef 0 (f i)) : y.suppSumProdDef 0 (∏ i ∈ t, f i) ∧ y.val (∏ i ∈ t, f i) = ∏ i ∈ t, y.val (f i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨by simpa using y.artin_galois_eq_lem_1500 hC.val_fld_270 (1 : k), by simpa using y.tensor_liouville_eq_zero_lem_2 hC⟩
  | insert j t hj ih =>
    have hj' := h j (Finset.mem_insert_self j t)
    obtain ⟨ih1, ih2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    refine ⟨by simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 hj' ih1, ?_⟩
    rw [y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hj' ih1, ih2]

theorem artin_galois_prop_lem_1036 (hC : LinearRecurrenceNs64) (X : Frame k K) (y : Place k K) (hy : y.suppSumProdDef 0 X.x) (a : k) :
    y.suppSumProdDef 0 (X.x - algebraMap k K a) :=
  y.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hy (y.artin_galois_eq_lem_1500 hC.val_fld_270 a)

theorem artin_galois_prop_lem_2304 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0) (y : Place k K) (hy : y.suppSumProdDef 0 X.x) :
    y.suppSumProdDef 0 (η * derivDef_8 X b ^ 2) := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  have h1 : y.suppSumProdDef 1 (X.x - algebraMap k K (y.val X.x)) := y.core_arithmetic_eq_lem_11278 hC hy
  obtain ⟨-, -, hK, h_val_ne_zero_hyp_18, -⟩ := (hy' y).2 (y.val X.x) h1
  have h_eq_hyp_4920 := artin_galois_prop_lem_832 hC X hη y
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i, hi⟩ := hc
    have hsplit : derivDef_8 X b = (X.x - algebraMap k K (b i)) *
        ∏ j ∈ Finset.univ.erase i, (X.x - algebraMap k K (b j)) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have he : y.suppSumProdDef (y.nat_deg_exists_lem (X.x - algebraMap k K (b i))) (X.x - algebraMap k K (b i)) := Or.inr le_rfl
    have h_prod_mem_hyp_4 := (prod_mem_lem_340 hC y (Finset.univ.erase i) (fun j => X.x - algebraMap k K (b j))
      fun j _ => artin_galois_prop_lem_1036 hC X y hy (b j)).1
    have h_step_hyp_28732 := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 he h_prod_mem_hyp_4
    rw [← hsplit] at h_step_hyp_28732
    have h_eq_hyp_270 := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_step_hyp_28732 h_step_hyp_28732
    rw [← pow_two] at h_eq_hyp_270
    have core_arithmetic_eq_lem_7230 := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_eq_hyp_4920 h_eq_hyp_270
    rw [hK, ← hi] at core_arithmetic_eq_lem_7230
    exact y.sum_mem_lem_1812 (by omega) core_arithmetic_eq_lem_7230
  · have hK0 := h_val_ne_zero_hyp_18 hc
    rw [hK0] at h_eq_hyp_4920
    have h_step_hyp_28732 : y.suppSumProdDef 0 (derivDef_8 X b) := (prod_mem_lem_340 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
      fun j _ => artin_galois_prop_lem_1036 hC X y hy (b j)).1
    have h_eq_hyp_270 := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_step_hyp_28732 h_step_hyp_28732
    rw [← pow_two] at h_eq_hyp_270
    simpa using y.matrix_linear_le_lem_176 hC.val_eq_lem_308 h_eq_hyp_4920 h_eq_hyp_270

theorem prod_eq_lem_204 (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0) {c : k} (hc : c ∉ Set.range b) (y : Place k K)
    (hy : y.suppSumProdDef 1 (X.x - algebraMap k K c)) :
    y.val (η * derivDef_8 X b ^ 2) = y.val η * (∏ j, (c - b j)) ^ 2 := by
  obtain ⟨-, -, -, -, hy'⟩ := hO k K X s b hB
  obtain ⟨hx, hxv, -, h_val_ne_zero_hyp_18, -⟩ := (hy' y).2 c hy
  have h_eq_hyp_4920 := artin_galois_prop_lem_832 hC X hη y
  rw [h_val_ne_zero_hyp_18 hc] at h_eq_hyp_4920
  have h_lt_hyp_1032 : y.suppSumProdDef 0 η := by simpa using h_eq_hyp_4920
  obtain ⟨hd, h_step_hyp_42908⟩ : y.suppSumProdDef 0 (derivDef_8 X b) ∧ y.val (derivDef_8 X b) = ∏ j, y.val (X.x - algebraMap k K (b j)) :=
    prod_mem_lem_340 hC y Finset.univ (fun j => X.x - algebraMap k K (b j))
    fun j _ => artin_galois_prop_lem_1036 hC X y hx (b j)
  have h_eq_hyp_4486 : y.val (derivDef_8 X b) = ∏ j, (c - b j) := by
    rw [h_step_hyp_42908]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [y.artin_galois_mem_lem_14 hC hx (y.artin_galois_eq_lem_1500 hC.val_fld_270 (b j)), hxv,
      y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
  rw [y.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h_lt_hyp_1032 (y.artin_galois_prop_lem_1450 hC hd 2),
    y.artin_galois_eq_zero_lem_8 hC hd, h_eq_hyp_4486]

theorem sum_prod_mem_lem_140 {s : ℕ} (b r : Fin s → k) {c : k} (hc : c ∉ Set.range b) :
    (∑ i, r i / (c - b i)) * (∏ j, (c - b j)) ^ 2 =
      (∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j)) * ∏ j, (c - b j) := by
  rw [pow_two, ← mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : c - b i ≠ 0 := sub_ne_zero.mpr fun h => hc ⟨i, h.symm⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp

theorem prod_mem_lem_14 {s : ℕ} (b r : Fin s → k) (i : Fin s) :
    (mvpoly_poly_exists_lem_126 b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
  simp only [mvpoly_poly_exists_lem_126, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.sum_eq_single i]
  · intro l _ hl
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hl h.symm, Finset.mem_univ i⟩) (sub_self _),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem ideal_exists_of_prime_lem (hC : LinearRecurrenceNs64) (hO : WittSubspaceNs1140) (h_step_hyp_15638 : NatDegStruct32) (h_step_hyp_27640 : IsSumEqPred48) (hRS : IsSumEqZeroPred16)
    (X : Frame k K) {s : ℕ} (b : Fin s → k) (hB : MatrixLinearNs118 X b) {η : K} (hη : η ∈ X.R 2 0) :
    IsArtinGaloisEqPred242 X (η * derivDef_8 X b) ∧
      mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b) = mvpoly_poly_exists_lem_126 b (fun i => matrixLinearDef_666 X (b i) η) ∧
      mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b ^ 2) = mvpoly_poly_exists_lem_126 b (fun i => matrixLinearDef_666 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
      ∀ u, mvpoly_poly_eq_lem_28 X b u η = ∑ i, u i * matrixLinearDef_666 X (b i) η := by
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (F := K)
  obtain ⟨hT, -, -, -, -⟩ := hO k K X s b hB
  set r : Fin s → k := fun i => matrixLinearDef_666 X (b i) η with hr
  set P : k[X] := ∏ j, (Polynomial.X - C (b j)) with hP
  have hreg : ∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 (η * derivDef_8 X b ^ 2) :=
    artin_galois_prop_lem_2304 hC hO X b hB hη
  have key : mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b ^ 2) = mvpoly_poly_exists_lem_126 b r * P := by
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_range b).infinite_compl
    intro c hc
    have hc' : c ∉ Set.range b := hc
    show (mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b ^ 2)).eval c = (mvpoly_poly_exists_lem_126 b r * P).eval c
    rw [h_step_hyp_27640 k K X s b hB _ hreg c hc']
    have matrix_eq_lem_1888 : (∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val (η * derivDef_8 X b ^ 2)) =
        ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 :=
      finsum_congr fun y => finsum_congr fun hy => prod_eq_lem_204 hC hO X b hB hη hc' y hy
    rw [matrix_eq_lem_1888]
    have hm : (∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val η) * (∏ j, (c - b j)) ^ 2 =
        ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val η * (∏ j, (c - b j)) ^ 2 := by
      rw [finsum_mul]
      refine finsum_congr fun y => ?_
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [← hm, ((hRS k K X s b hB η hη).2 c hc'), sum_prod_mem_lem_140 b r hc']
    simp [hP, mvpoly_poly_exists_lem_126, eval_finsetSum, eval_prod]
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k X.x)) := by
    rw [← transcendental_iff_injective,
      ← transcendental_algebraMap_iff (algebraMap k⟮X.x⟯ K).injective, AdjoinSimple.algebraMap_gen]
    exact hT
  have hd : algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) = derivDef_8 X b := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hP, poly_prod_eq_lem_6]
  have core_arithmetic_exists_lem_828 : aeval (AdjoinSimple.gen k X.x) P ≠ 0 := by
    intro h
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (b j)).ne_zero
    exact hP0 (hinj (h.trans (map_zero _).symm))
  have h_step_hyp_2822 : IsArtinGaloisEqPred242 X (η * derivDef_8 X b ^ 2) := (h_step_hyp_15638 k K X _ hreg).1
  have h_step_hyp_43002 : Algebra.trace k⟮X.x⟯ K (η * derivDef_8 X b ^ 2) =
      aeval (AdjoinSimple.gen k X.x) P * Algebra.trace k⟮X.x⟯ K (η * derivDef_8 X b) := by
    rw [← hd, show η * (algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) ^ 2 =
      algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P) *
        (η * algebraMap k⟮X.x⟯ K (aeval (AdjoinSimple.gen k X.x) P)) by ring,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
  have h_eq_hyp_1724 : Algebra.trace k⟮X.x⟯ K (η * derivDef_8 X b) = aeval (AdjoinSimple.gen k X.x) (mvpoly_poly_exists_lem_126 b r) := by
    have h := h_step_hyp_2822
    rw [IsArtinGaloisEqPred242, key, map_mul, h_step_hyp_43002] at h
    apply mul_left_cancel₀ core_arithmetic_exists_lem_828
    rw [← h, mul_comm]
  have h_step_hyp_9216 : IsArtinGaloisEqPred242 X (η * derivDef_8 X b) := Classical.epsilon_spec (p := fun p =>
    aeval (AdjoinSimple.gen k X.x) p = Algebra.trace k⟮X.x⟯ K (η * derivDef_8 X b)) ⟨mvpoly_poly_exists_lem_126 b r, h_eq_hyp_1724.symm⟩
  have h_step_hyp_17812 : mvpoly_poly_eq_lem_4 X (η * derivDef_8 X b) = mvpoly_poly_exists_lem_126 b r := hinj (by rw [h_step_hyp_9216, h_eq_hyp_1724])
  refine ⟨h_step_hyp_9216, h_step_hyp_17812, key, fun u => ?_⟩
  simp only [mvpoly_poly_eq_lem_28, h_step_hyp_17812]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => Finset.ne_of_mem_erase hj (hB.inj h).symm
  rw [prod_mem_lem_14, mul_div_assoc, mul_div_assoc, div_self hQ, mul_one]

end Arithmetic2.Parshin.Val.ArtinGaloisNs3118

namespace Arithmetic2.Parshin.Val

theorem witt_subspace_eq_lem_662 : IsWittSubspaceEqPred480 := by
  intro hC hO h_step_hyp_15638 h_step_hyp_27640 hRS k K _ _ _ _ X s b hB η hη
  exact ArtinGaloisNs3118.ideal_exists_of_prime_lem hC hO h_step_hyp_15638 h_step_hyp_27640 hRS X b hB hη

end Arithmetic2.Parshin.Val
