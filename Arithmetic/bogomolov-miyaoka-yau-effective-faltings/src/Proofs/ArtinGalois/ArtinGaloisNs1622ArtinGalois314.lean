import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred8
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1622

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : MatrixLinearNs2202 L}
  (X : Frame Ω F) (M : ComplexAnalyticNs64 Ω F S)

def artinGaloisDef_314 (β : S.CoreArithmeticNs3758) : F := M.gen X β / (M.par β * (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)))

def sumDef_66 (D : Finset (Place Ω F)) (cs : Place Ω F → Ω) (β : S.CoreArithmeticNs3758) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def IsWittProdEqZeroPred {ρ : ℕ} (P : Finset S.CoreArithmeticNs3758) (io : S.CoreArithmeticNs3758 → Fin ρ) (D : Finset (Place Ω F))
    (cs : Fin ρ → Place Ω F → Ω) (β : S.CoreArithmeticNs3758) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β then artinGaloisDef_314 X M β else 0) + sumDef_66 X M D (cs j) β

theorem artin_galois_eq_zero_lem_514 {D : Finset (Place Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.convexMeasureDef_14) (cs : Place Ω F → Ω)
    {β : S.CoreArithmeticNs3758} (hβ : β ∈ S.convexMeasureDef_14) : sumDef_66 X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem artin_galois_eq_lem_1468 {D : Finset (Place Ω F)} (hinj : Set.InjOn M.sp D) (cs : Place Ω F → Ω)
    {y : Place Ω F} (hy : y ∈ D) : sumDef_66 X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold sumDef_66
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' coeff_ne_zero_of_val_lem
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) coeff_ne_zero_of_val_lem

theorem artin_galois_eq_lem_4104 {β : S.CoreArithmeticNs3758} (hg : M.gen X (S.matrix_linear_eq_lem_3368 β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0) (hxy : M.par β - M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0) :
    artinGaloisDef_314 X M (S.matrix_linear_eq_lem_3368 β) = artinGaloisDef_314 X M β + M.gen X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) := by
  unfold artinGaloisDef_314
  rw [S.prop_fld_1118, hg]
  have hyx : M.par (S.matrix_linear_eq_lem_3368 β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem artin_galois_mem_lem_1082 {ρ : ℕ} {P : Finset S.CoreArithmeticNs3758} (hsub : P ⊆ S.convexMeasureDef_14) {io : S.CoreArithmeticNs3758 → Fin ρ}
    (h_le_hyp_2316 : ∀ β, io (S.matrix_linear_eq_lem_3368 β) = io β) {D : Finset (Place Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.convexMeasureDef_14)
    (cs : Fin ρ → Place Ω F → Ω)
    (hn : ∀ β ∈ S.convexMeasureDef_14, M.gen X (S.matrix_linear_eq_lem_3368 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 ∧
      M.par β - M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0) (β : S.CoreArithmeticNs3758) (j : Fin ρ) :
    IsWittProdEqZeroPred X M P io D cs (S.matrix_linear_eq_lem_3368 β) j = IsWittProdEqZeroPred X M P io D cs β j +
      if (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β)) else 0 := by
  by_cases hβ : β ∈ S.convexMeasureDef_14
  · have hβ' : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := S.artin_galois_ne_zero_lem_92.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) ∧ j = io (S.matrix_linear_eq_lem_3368 β)) ↔
        ((β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β) := by
      rw [S.prop_fld_1118, h_le_hyp_2316, or_comm]
    unfold IsWittProdEqZeroPred
    rw [artin_galois_eq_zero_lem_514 X M hD _ hβ, artin_galois_eq_zero_lem_514 X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, artin_galois_eq_lem_4104 X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.matrix_linear_eq_lem_3368 β = β := S.core_arithmetic_iff_lem_156.1 hβ
    have h : ¬((β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem artin_galois_ne_zero_lem_206 {β : S.CoreArithmeticNs3758} (h : M.val_le_lem_110 X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [ComplexAnalyticNs64.val_le_lem_110, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure ConvexMeasureNs1966 (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : ComplexAnalyticNs64 Ω F S) : Prop where
  complex_analytic_eq_lem_98 : ∀ β x, M.Over x β → x.nat_deg_exists_lem (M.gen X β) = X.K x
  MvpolyPolyCardStruct48 : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.convexMeasureDef_14, ∀ x, M.Over x β → x.nat_deg_exists_lem (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.nat_deg_exists_lem (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.convexMeasureDef_14, M.gen X (S.matrix_linear_eq_lem_3368 β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 ∧
    M.par β - M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0
  prop_fld_616 : ∀ β, M.par β ∈ M.CoreArithmeticNs16 β
  prop_fld_42 : ∀ β, M.v β.1 (M.par β) = 1
  prop_fld_2282 : ∀ β ∈ S.convexMeasureDef_14, M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem core_arithmetic_eq_lem_24 [Algebra L Ω] [MatrixLinearNs232 Ω F] (k : ArtinGaloisNs206) {t : Ω} (hB : CoreArithmeticValuesNs L t) (X : Frame Ω F) (b : ArtinGaloisDefsNs6 L t)
    (M : ComplexAnalyticNs64 Ω F S) (hM : IsModel X b.1 M) : ConvexMeasureNs1966 X b.1 M := by
  have hpre := hM.pre
  have h_eq_hyp_4358 := k.loc.complex_analytic_eq_lem_98 L Ω F t hB X b S M hpre
  have h_eq_hyp_8810 := k.loc.coord L Ω F t hB X b S M hpre
  have coreArithmeticDef_2740 : ∀ β ∈ S.convexMeasureDef_14, M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 ∧ M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.matrix_linear_eq_lem_3368 β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(h_eq_hyp_8810 β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (h_eq_hyp_4358 β).1 x hx, fun β => artin_galois_ne_zero_lem_206 X M (h_eq_hyp_4358 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((h_eq_hyp_8810 β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (h_eq_hyp_8810 β).2.2.1,
    fun β hβ => (coreArithmeticDef_2740 β hβ).2, fun β x hx => ((h_eq_hyp_8810 β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (h_eq_hyp_8810 β).2.1 _ ((h_eq_hyp_8810 β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := coreArithmeticDef_2740 β hβ
    refine ⟨(k.loc.val_fld_974 L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (h_eq_hyp_8810 β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [MatrixLinearNs232 Ω F]

theorem artin_galois_prop_lem_2642 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} (hF : ConvexMeasureNs1966 X b M) {ρ : ℕ} {P : Finset S.CoreArithmeticNs3758} (hsub : P ⊆ S.convexMeasureDef_14)
    {io : S.CoreArithmeticNs3758 → Fin ρ} {D : Finset (Place Ω F)} (cs : Fin ρ → Place Ω F → Ω) {Y Y' : S.CoreArithmeticNs3758 → Place Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.nat_deg_exists_lem (M.par β - M.par (S.matrix_linear_eq_lem_3368 β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : Place Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.suppSumProdDef (X.K x) (IsWittProdEqZeroPred X M P io D cs (M.sp x) j) := by
  have hM := hC.val_eq_lem_308
  refine hC.artinGaloisDef_482 Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.convexMeasureDef_14 := h.1.elim (fun h => hsub h) fun h => S.artin_galois_ne_zero_lem_92.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.nat_deg_exists_lem (M.par (M.sp x) - M.par (S.matrix_linear_eq_lem_3368 (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.core_arithmetic_iff_lem_880 x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.matrix_linear_eq_lem_3368 (M.sp x)) =
              -(M.par (S.matrix_linear_eq_lem_3368 (M.sp x)) - M.par (S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 (M.sp x)))) := by
            rw [S.prop_fld_1118]
            ring
          rw [e, x.artin_galois_eq_lem_102 hM, hY _ h1 x (M.core_arithmetic_iff_lem_572.2 (M.core_arithmetic_iff_lem_880 x)),
            ite_eq_right (by simpa using hx _ h1)]
      have coeff_ne_zero_of_val_lem : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.matrix_linear_eq_lem_3368 (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [artinGaloisDef_314, x.matrix_linear_iff_lem_570 (div_ne_zero (hF.MvpolyPolyCardStruct48 _) coeff_ne_zero_of_val_lem), x.sum_prod_ne_zero_lem_10 hM (hF.MvpolyPolyCardStruct48 _) coeff_ne_zero_of_val_lem,
        hM Ω F x _ _ hpx hxy, hF.complex_analytic_eq_lem_98 _ x (M.core_arithmetic_iff_lem_880 x), hF.clear _ hβ x (M.core_arithmetic_iff_lem_880 x), hd]
      simp
    · exact x.matrix_linear_le_lem_2294 _
  · refine x.sum_mem_lem_1008 hC.artinGaloisDef_482 _ _ _ fun y hy => ?_
    obtain ⟨h_mem_hyp_2138, mvpoly_poly_submodule_exists_lem_6⟩ := Finset.mem_filter.1 hy
    have h_mem_hyp_1504 : M.Over y (M.sp x) := by
      rw [← mvpoly_poly_submodule_exists_lem_6]
      exact M.core_arithmetic_iff_lem_880 y
    have coeff_ne_zero_of_val_lem : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.core_arithmetic_iff_lem_880 x) h_mem_hyp_1504 (sub_eq_zero.1 e)]
      exact h_mem_hyp_2138)
    have complexAnalyticDef_58 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.val_fld_270 Ω F x _ coeff_ne_zero_of_val_lem
    have hz : x.nat_deg_exists_lem (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [complexAnalyticDef_58, x.core_arithmetic_eq_lem_19856 hC ((map_ne_zero _).2 coeff_ne_zero_of_val_lem) (by rw [hc0, hF.coord _ x (M.core_arithmetic_iff_lem_880 x)]; norm_num),
        hc0]
    by_cases h_step_hyp_21172 : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [h_step_hyp_21172, div_zero, mul_zero]
      exact x.matrix_linear_le_lem_2294 _
    have h2 : x.suppSumProdDef (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.matrix_linear_iff_lem_570 (div_ne_zero (hF.MvpolyPolyCardStruct48 _) h_step_hyp_21172), x.sum_prod_ne_zero_lem_10 hM (hF.MvpolyPolyCardStruct48 _) h_step_hyp_21172, hF.complex_analytic_eq_lem_98 _ x (M.core_arithmetic_iff_lem_880 x),
        hz, sub_zero]
    simpa using x.matrix_linear_le_lem_176 hM (x.artin_galois_eq_lem_1500 hC.val_fld_270 (cs j y)) h2

theorem artin_galois_eq_lem_1824 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} (hF : ConvexMeasureNs1966 X b M) {ρ : ℕ} {P : Finset S.CoreArithmeticNs3758} (hsub : P ⊆ S.convexMeasureDef_14)
    {io : S.CoreArithmeticNs3758 → Fin ρ} {D : Finset (Place Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.convexMeasureDef_14) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → Place Ω F → Ω) {y : Place Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.suppSumProdDef (-(2 * X.K y)) q) :
    X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.val_eq_lem_308
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.matrix_linear_eq_lem_3368 (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.core_arithmetic_iff_lem_156.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold IsWittProdEqZeroPred
  rw [ite_eq_right hc, zero_add, artin_galois_eq_lem_1468 X M hinj _ hy, mul_assoc,
    (hC.val_fld_5768 Ω F X y _ 0 (cs j y)).2]
  congr 1
  have matrix_linear_eq_lem_13028 := hF.coord _ y (M.core_arithmetic_iff_lem_880 y)
  have h_step_hyp_21172 : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.artin_galois_eq_zero_lem_4] at matrix_linear_eq_lem_13028
    exact zero_ne_one matrix_linear_eq_lem_13028
  have h1 : y.suppSumProdDef (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.matrix_linear_iff_lem_570 (div_ne_zero (hF.MvpolyPolyCardStruct48 _) h_step_hyp_21172), y.sum_prod_ne_zero_lem_10 hM (hF.MvpolyPolyCardStruct48 _) h_step_hyp_21172, hF.complex_analytic_eq_lem_98 _ y (M.core_arithmetic_iff_lem_880 y), matrix_linear_eq_lem_13028]
  rw [hC.val_fld_2530 Ω F X y _ _ matrix_linear_eq_lem_13028 (y.sum_mem_lem_1812 (le_of_eq (by ring)) (y.matrix_linear_le_lem_176 hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [ComplexAnalyticNs64.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.MvpolyPolyCardStruct48 (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem artin_galois_eq_lem_140 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} (hF : ConvexMeasureNs1966 X b M) {ρ : ℕ} {P : Finset S.CoreArithmeticNs3758} (hsub : P ⊆ S.convexMeasureDef_14)
    {io : S.CoreArithmeticNs3758 → Fin ρ} (h_le_hyp_2316 : ∀ β, io (S.matrix_linear_eq_lem_3368 β) = io β) {D : Finset (Place Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.convexMeasureDef_14) (cs : Fin ρ → Place Ω F → Ω) {β : S.CoreArithmeticNs3758} (hβ : β ∈ P) {y : Place Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.suppSumProdDef (-(2 * X.K y)) q) :
    X.tensor_liouville_le_lem_2 y (IsWittProdEqZeroPred X M P io D cs (M.sp y) j * q) = if j = io β then X.tensor_liouville_le_lem_2 y (artinGaloisDef_314 X M β * q) else 0 := by
  have hM := hC.val_eq_lem_308
  have h_le_hyp_8284 := hsub hβ
  have h_eq_hyp_7464 := S.artin_galois_ne_zero_lem_92.2 h_le_hyp_8284
  have witt_subspace_eq_zero_lem_174 : X.tensor_liouville_le_lem_2 y 0 = 0 := by simpa using (hC.val_fld_5768 Ω F X y 0 0 0).2
  rcases M.witt_subspace_eq_lem_1676 hy (M.core_arithmetic_iff_lem_880 y) with e | e
  · unfold IsWittProdEqZeroPred
    rw [e, artin_galois_eq_zero_lem_514 X M hD _ h_le_hyp_8284, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, witt_subspace_eq_zero_lem_174]
  · have hc : ((S.matrix_linear_eq_lem_3368 β ∈ P ∨ S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β) ∈ P) ∧ j = io (S.matrix_linear_eq_lem_3368 β)) ↔ j = io β := by
      rw [S.prop_fld_1118, h_le_hyp_2316]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold IsWittProdEqZeroPred
    rw [e, artin_galois_eq_zero_lem_514 X M hD _ h_eq_hyp_7464, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β h_le_hyp_8284
      have hxy0 : M.par β * M.par (S.matrix_linear_eq_lem_3368 β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.suppSumProdDef (X.K y) (M.gen X β / (M.par β * M.par (S.matrix_linear_eq_lem_3368 β))) := by
        rw [y.matrix_linear_iff_lem_570 (div_ne_zero (hF.MvpolyPolyCardStruct48 β) hxy0), y.sum_prod_ne_zero_lem_10 hM (hF.MvpolyPolyCardStruct48 β) hxy0, hM Ω F y _ _ hx hy',
          hF.complex_analytic_eq_lem_98 β y hy, hF.clear β h_le_hyp_8284 y hy, hF.clear _ h_eq_hyp_7464 y (M.core_arithmetic_iff_lem_572.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, artin_galois_eq_lem_4104 X M hg hx hy' hxy, add_mul,
        (hC.val_fld_5768 Ω F X y _ _ 0).1,
        hC.val_fld_6264 Ω F X y _ (y.sum_mem_lem_1812 (le_of_eq (by ring)) (y.matrix_linear_le_lem_176 hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, witt_subspace_eq_zero_lem_174]

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1622
