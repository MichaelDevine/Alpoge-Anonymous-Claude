import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmetic1578
import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem matrix_linear_eq_lem_11776 : IsMatrixLinearEqPred758 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co lo convex_measure_le_lem_2416 kl matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972 absDef_184 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := absDef_184 L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.deriv_sum_eq_of_coeff_lem i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have sum_ne_zero_of_abs_lem : ∀ q ∈ X.R 2 0, IsAbsExistsPred188 X 2 b.1 q ≤ 1 → MatrixLinearExpansionNs b.1 (sumDef_80 X a₀ q) (∑ x ∈ D, (M.sp x).2.mvpoly_poly_tot_deg_exists_lem
      (coreArithmeticDef_2488 M (M.sp x)) (-1) (M.norm_le_lem_972 X 2 q _ / (S.X _).D (coreArithmeticDef_2488 M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (cen M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, convex_measure_le_lem_2416 Ω F X d a D _ N hI.lift hI.combinatoricsGraphDef_72 q hq]
    refine sum_mem_lem_1656 _ fun x hx => ?_
    obtain ⟨-, c2, matrix_linear_eq_lem_12938, -, combinatoricsGraphDef_290, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have core_arithmetic_eq_lem_15176 := (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le core_arithmetic_eq_lem_15176
    rw [← (par _ 2 q).2 core_arithmetic_eq_lem_15176, ← hM.zmod_le_lem_74 _ _ _ v1 ((le _ _).trans matrix_linear_eq_lem_12938.le), c2, ← zpow_ofNat]
    refine combinatoricsGraphDef_290 _ (hM.toCoreArithmeticNs1792.core_arithmetic_le_lem_4136 v1 ((le _ _).trans matrix_linear_eq_lem_12938.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((artin_galois_le_lem_818.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (artin_galois_iff_lem_136 cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1
      (hI.combinatoricsGraphDef_72.2 y fun h => hy (hD.1 h hx e)) (cen M x)).1
      (y.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 ((hM.par _).1.1 y (Or.inl e)) (y.artin_galois_eq_lem_1500 cl.val_fld_270 _))
    simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.val_le_lem_110 X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : IsAbsExistsPred188 X 2 b.1 q = b.1 c := by rw [(polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (artin_galois_le_lem_818.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show sumDef_80 X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (sum_ne_zero_of_abs_lem _ (Submodule.smul_mem _ c⁻¹ hq) ((matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [core_arithmetic_le_lem_1430 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (norm_le_lem_972 L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((artin_galois_le_lem_818.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (core_arithmetic_eq_zero_lem_270 M ▸
      ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) hq 1).1 h1))).1
    choose T T1 MatrixLinearNs352 using fun i => cl.val_fld_2920 L _ (S.X i) (M.norm_le_lem_972 X 2 q i * coreArithmeticDef_2802 M a i)
    have := sum_ne_zero_of_abs_lem q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).tensor_liouville_le_lem_2 (M.sp x).2 (M.norm_le_lem_972 X 2 q _ * coreArithmeticDef_2802 M a _)),
      ← Finset.sum_image (f := fun β : S.CoreArithmeticNs3758 => (S.X _).tensor_liouville_le_lem_2 β.2 (M.norm_le_lem_972 X 2 q _ * coreArithmeticDef_2802 M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [MatrixLinearNs352, MatrixLinearExpansionNs] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (artin_galois_iff_lem_136 cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← core_arithmetic_iff_lem_416 co (sp β).1] at h2
      refine cl.val_fld_6264 L _ _ _ _ (β.2.sum_mem_lem_1812 (le_of_eq ?_) (β.2.matrix_linear_le_lem_176 cl.val_eq_lem_308 h3 h2))
      simp [(artin_galois_le_lem_818.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 _ (sp (M.sp x)).1
      rw [(matrix_linear_exists_lem_470 L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ matrix_linear_eq_lem_12938.le, combinatoricsGraphDef_634,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
