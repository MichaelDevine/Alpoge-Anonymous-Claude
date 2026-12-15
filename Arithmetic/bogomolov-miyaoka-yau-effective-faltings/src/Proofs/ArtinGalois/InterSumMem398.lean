import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace General

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem sum_mem_lem_398 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64) (x : Place k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.suppSumProdDef 0 (a i)) :
    x.suppSumProdDef 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0⟩
  | insert j A hj ih =>
    have h1 : x.suppSumProdDef 0 (algebraMap k F (c j) * a j) := by
      simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (x.artin_galois_eq_lem_1500 hC.val_fld_270 (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h1 ih.1,
      ih.2, ← Algebra.smul_def, x.val_eq_of_prime_spectrum_ideal_lem hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.artinGaloisDef_482 k F x 0 _ _ h1 ih.1, rfl⟩

theorem IsConvexMeasureIffPred18 [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) (hF : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) {s : ι → F} (hs : s ≠ 0) (y : Place Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → convex_measure_mem_of_norm_lem_2 Ω s l ≠ 0 ∧ polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l) y = 0 := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨f1, f2, ⟨i, hi, linear_recurrence_eq_lem_228⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.suppSumProdDef 0 (s e / s i) := fun e => by
    have := y.matrix_linear_le_lem_176 hC.val_eq_lem_308 (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hi, linear_recurrence_eq_lem_228]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.tensor_liouville_eq_zero_lem_2 hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := sum_mem_lem_398 hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = convex_measure_mem_of_norm_lem_2 Ω s l / s i := by
    simp only [convex_measure_mem_of_norm_lem_2, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (convex_measure_mem_of_norm_lem_2 Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : convex_measure_mem_of_norm_lem_2 Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0)
  have h5 := (y.core_arithmetic_iff_lem_16 hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 h4 hi, linear_recurrence_eq_lem_228] at h5
  exact ⟨h4, by rw [polynomial_rings_eq_lem_776, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 h4, f1, ← sub_eq_add_neg, h5]⟩

end General

theorem artin_galois_eq_lem_10250 : IsIdealEqPred8 := by
  intro k abs_exists_lem_148 hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  obtain ⟨X⟩ := k.zmod_eq_of_lin_indep_lem_2 (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, IsConvexMeasureExistsPred82⟩ := abs_exists_lem_148.atlas L Ω F t ht X Φ
  choose z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 using General.IsConvexMeasureIffPred18 k hF ht hs0
  obtain ⟨y₀⟩ := (hC.val_fld_5518 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => matrix_linear_ne_zero_lem_38 y l (hl _ (Finset.mem_erase.2 ⟨matrix_linear_mem_lem_1776 y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, coreArithmeticDef_2204, artin_galois_eq_lem_10278, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, -⟩ := abs_exists_lem_148.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases IsConvexMeasureExistsPred82 b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (convex_measure_mem_of_norm_lem_2 Ω s l) / artinGaloisDef_732 (𝒜.M b) (IsArtinGaloisNeZeroPred2 (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (artin_galois_eq_lem_10278 i).2, div_mul_cancel₀ _ (core_arithmetic_le_lem_1400 i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, matrix_linear_le_lem_238⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, artin_galois_eq_lem_1364⟩ := coreArithmeticDef_2204 β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at artin_galois_eq_lem_1364
  have hV := (hM b).toCoreArithmeticNs1792
  have hc : ∀ e, (𝒜.M b).v β.1 (IsAbelianHeightsLePred24 Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.artin_galois_exists_lem_4 _
  obtain ⟨e1, e2⟩ := hV.sum_eq_lem_1344 (i := β.1) Finset.univ (fun e => IsAbelianHeightsLePred24 Ω (l e) * (s e / s a))
    fun e _ => hV.core_arithmetic_le_lem_4136 (hc e) (artin_galois_eq_lem_1364 e).2.1
  have e : ∑ e, IsAbelianHeightsLePred24 Ω (l e) * (s e / s a) = convex_measure_mem_of_norm_lem_2 Ω s l / s a := by simp only [convex_measure_mem_of_norm_lem_2, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.zmod_le_lem_74 β.1 _ _ (hc e) (artin_galois_eq_lem_1364 e).2.1, hV.val_iff_lem_208] at e1
  have matrix_linear_eq_lem_9940 := (General.sum_mem_lem_398 hC β.2 Finset.univ l _ fun e => ((k.coreArithmeticDef_8 ht X (hM b)).value β _ (artin_galois_eq_lem_1364 e)).1).2
  have matrix_linear_eq_lem_662 : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← matrix_linear_le_lem_238 _ (hs.2 a a), div_self ha0, CoreArithmeticNs3360.ev, hV.ideal_iff_lem_106, β.2.tensor_liouville_eq_zero_lem_2 hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have matrix_linear_eq_lem_8308 := (hV.core_arithmetic_iff_lem_1046 e2).2 fun h => matrix_linear_eq_lem_662 (by
    rw [← e1, h] at matrix_linear_eq_lem_9940
    simp only [dotProduct, fun e => (matrix_linear_le_lem_238 _ (hs.2 e a)).symm, CoreArithmeticNs3360.ev, ← matrix_linear_eq_lem_9940]
    simpa using β.2.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at matrix_linear_eq_lem_8308
  rw [one_mul, ← (artin_galois_eq_lem_10278 _).2, (polynomial_rings_le_lem_1078 β).2.2.1, matrix_linear_eq_lem_8308, ha]

end Arithmetic2.Parshin.Inter
