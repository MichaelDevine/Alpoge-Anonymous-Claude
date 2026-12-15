import Proofs.MatrixLinear.VariantsMatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs86Done

namespace Arithmetic2.CoreArithmeticNs3662.Variants

open Module MatrixLinearNs86
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem schemes_curves_ne_zero_lem_2 : IsTensorLiouvilleEventuallyPred := matrix_linear_eq_lem_13598 matrix_linear_eq_lem_7300 (core_arithmetic_eq_lem_6560 matrix_linear_eq_lem_7300) core_arithmetic_eq_lem_25362

theorem primeDef_188 : WittSubspaceNs46 := wittDef_62 core_arithmetic_eq_lem_25362 schemes_curves_ne_zero_lem_2

theorem abelian_heights_eq_zero_lem : IsMatrixLinearEqZeroPred40 := core_arithmetic_eq_lem_10720 core_arithmetic_eq_lem_25362 schemes_curves_ne_zero_lem_2 primeDef_188 (matrix_linear_mem_lem_1968 matrix_linear_eq_lem_7300 core_arithmetic_eq_lem_25362 matrix_linear_eq_lem_10380)

def IsSubmoduleDisjointExistsPred : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => S.IsMatrixLinearIffPred42 → ∀ d (D₀ : Finset (Place Ω F))
  (ρ : S.CoreArithmeticNs3758 → L), IsIntegrableSubmoduleLogEqPred b d → Flat L b d → (∀ β ∈ S.convexMeasureDef_14, ∃ c, IsCoreArithmeticEqPred2454 M β c ∧ MatrixLinearExpansionNs b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place Ω F)) (N : ℕ) (σ : L), ConvexMeasureNs256 d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      CoreArithmeticNs524 a D (cen M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q → ∃ τ, IsMatrixLinearPropPred18 X n a D (cen M) N q τ ∧
          MatrixLinearExpansionNs b (4 * τ) ((matrixLinearDef_210 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.convexMeasureDef_14, ρ β)

def IsMatrixLinearExistsPred584 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), IsSubmodulePropPred Ω e (C.X.R n 0) → IsSubmodulePropPred Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L)
    (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M → S.IsMatrixLinearIffPred42 → ∃ ρ : ℚ, IsCoreArithmeticLtPred66 b τ ρ ∧
      (ρ : ℝ) = 13 * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν n b) e) - matrixLinearDef_210 n * matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - matrixLinearDef_210 n) * M.matrix_linear_eq_lem_60

theorem matrix_linear_prop_lem_940 (cl : LinearRecurrenceNs64) (ad : DegStruct10) (artin_galois_le_lem_818 : CoreArithmeticNs3288) (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (rr : FinrankSumStruct12) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred176) :
    IsSubmoduleDisjointExistsPred := by
  have co := core_arithmetic_eq_lem_7250 cl
  have la := artin_galois_eq_zero_lem_268 cl
  have lo := core_arithmetic_eq_lem_10496 cl co la
  have matrix_linear_iff_lem_120 := core_arithmetic_eq_lem_2544 cl ad artin_galois_le_lem_818 polynomial_rings_eq_lem_4466
  have rc := core_arithmetic_eq_lem_24902 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co matrix_linear_iff_lem_120
  have matrix_linear_exists_lem_470 := core_arithmetic_eq_lem_21114 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 la matrix_linear_iff_lem_120
  have norm_le_lem_972 := core_arithmetic_eq_lem_4122 cl artin_galois_le_lem_818 co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470
  have absDef_184 := matrix_linear_eq_lem_498 cl co la lo matrix_linear_iff_lem_120 rc norm_le_lem_972 (submodule_eq_lem_276 ad) (sum_mem_lem_554 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr co la lo matrix_linear_iff_lem_120 rc)
  have IsMvpolyPolyCoeffNeZeroPred := matrix_linear_eq_lem_7796 cl polynomial_rings_eq_lem_4466 co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := absDef_184 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := norm_le_lem_972 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := matrix_linear_mem_lem_252 matrix_linear_eq_lem_7300 core_arithmetic_eq_lem_25362 schemes_curves_ne_zero_lem_2 primeDef_188 cl artin_galois_le_lem_818 co la abelian_heights_eq_zero_lem
    (core_arithmetic_eq_lem_16628 (core_arithmetic_eq_lem_9332 cl co la lo)) (matrix_linear_eq_lem_12690 cl artin_galois_le_lem_818) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.combinatoricsGraphDef_72, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : Place Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, MatrixLinearNs2040 X n x (cen M x) (e x) ∧ ∀ j i, M.val_le_lem_110 X n i (e x j) ≤ 1) ∧
      IsCoreArithmeticPropPred56 X n a D (cen M) N e q τ ∧ (∀ y ∈ S.CoreArithmeticStepNs2 n 0, ∃ q ∈ X.R n 0, IsAbsExistsPred188 X n b.1 q ≤ 1 ∧ M.norm_le_lem_972 X n q = y) ∧
      ((∀ x ∈ D, IsCoreArithmeticMemPred38 S n (M.sp x) (coreArithmeticDef_2488 M) fun j => M.norm_le_lem_972 X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        IsCoreArithmeticEqPred1172 S 1 (coreArithmeticDef_2488 M) β (matrix_linear_eq_lem_8260 i) (M.norm_le_lem_972 X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := matrix_linear_exists_lem_1090 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co rc mvpoly_poly_le_of_submodule_lem L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := matrix_linear_exists_of_submodule_lem_10 X cl co la lo ha.lift ha.combinatoricsGraphDef_72 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => matrix_linear_eq_lem_366 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr co matrix_linear_iff_lem_120 rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (sum_exists_lem_10 cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.combinatoricsGraphDef_72 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        artin_galois_le_lem_818.combinatorics_graph_eq_lem_462 L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := IsMvpolyPolyCoeffNeZeroPred L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (submodule_exists_lem_26 polynomial_rings_eq_lem_4466 matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.convexMeasureDef_14, ρ β = 2 * ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β := by
    have : ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) (S.matrix_linear_eq_lem_3368 β) = ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β := by
      have mem : ∀ β ∈ S.convexMeasureDef_14, S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := fun β hβ => by
        simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.prop_fld_1118] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.matrix_linear_eq_lem_3368 S.matrix_linear_eq_lem_3368 mem mem (fun β _ => S.prop_fld_1118 β) (fun β _ => S.prop_fld_1118 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem matrix_linear_prop_lem_1164 (cl : LinearRecurrenceNs64) (ad : DegStruct10) (artin_galois_le_lem_818 : CoreArithmeticNs3288) (bu : IsLinIndepSubmoduleExistsPred6) (mvpoly_poly_eq_lem_1986 : IsCoreArithmeticEqPred2660)
    (lt : IsSubmoduleDisjointExistsPred) : IsMatrixLinearExistsPred584 := by
  have co := core_arithmetic_eq_lem_7250 cl
  have la := artin_galois_eq_zero_lem_268 cl
  have lo := core_arithmetic_eq_lem_10496 cl co la
  have core_arithmetic_eq_lem_17194 := sum_exists_lem_10 cl co lo
  have cp := matrix_linear_mem_lem_752 cl co la (matrix_linear_mem_lem_658 cl co lo)
    (matrix_linear_prop_lem_888 matrix_linear_eq_lem_7300 core_arithmetic_eq_lem_25362 schemes_curves_ne_zero_lem_2 primeDef_188 cl co la abelian_heights_eq_zero_lem (core_arithmetic_eq_lem_9332 cl co la lo))
  have IsCoreArithmeticEqPred2272 := matrix_linear_eq_lem_2000 cl co sum_prod_mem_lem_244
  have al := artin_galois_eq_lem_308 cl (artin_galois_eq_lem_922 cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he matrix_linear_eq_zero_lem_1192
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, h_finrank_le_hyp_120, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), IsSubmodulePropPred Ω e (C.X.R n 0) →
      ∃ τ, IsMatrixLinearPropPred18 C.X n a₀ D₀ (fun P => P.polynomial_rings_exists_lem_18) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : Place Ω F => matrix_linear_exists_lem_1126 C.X cl co (P.matrix_linear_exists_lem_1188 cl.val_fld_3306)
      exact (matrix_linear_exists_of_submodule_lem_10 C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : Place Ω F => (core_arithmetic_eq_lem_17194 Ω F C.X n).1 hg hn P _ (P.matrix_linear_exists_lem_1188 cl.val_fld_3306)
    obtain ⟨τ, hτ⟩ := (core_arithmetic_eq_lem_17194 Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' matrix_linear_eq_zero_lem_1192
  refine ⟨13 * τ - matrixLinearDef_210 n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, diff_on_diff_exists_lem_8, log_height_finrank_le_lem_62, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.convexMeasureDef_14 → M.mvpolyPolySuppDef β = ρ ∧ ∃ c, IsCoreArithmeticEqPred2454 M β c ∧ MatrixLinearExpansionNs b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := log_height_finrank_le_lem_62 c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [MatrixLinearExpansionNs] using h2⟩⟩
      have h3 := (artin_galois_le_lem_818.coord L Ω F t ht C.X b S M hM.pre (S.matrix_linear_eq_lem_3368 β)).2.2.1
      rw [← h1, ← hM.ext (S.matrix_linear_eq_lem_3368 β).1, ← hc, map_mul, h3, mul_one, ComplexAnalyticNs64.mvpolyPolySuppDef]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, coeff_ne_zero_of_val_lem, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) diff_on_diff_exists_lem_8
    (fun c => by simp [h_finrank_le_hyp_120]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis coeff_ne_zero_of_val_lem
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.artin_galois_exists_lem_4 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, IsSubmodulePropPred Ω e (C.X.R n 0) →
      IsMatrixLinearPropPred18 C.X n a₀ D₀ (fun P => P.polynomial_rings_exists_lem_18) N₀ e τ → ∃ κ : ℚ, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + matrixLinearDef_210 n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.convexMeasureDef_14, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := MatrixLinearNs2752.change (hn.eq_or_lt.elim (fun h => h ▸ (mvpoly_poly_eq_lem_1986 L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : AbelianHeightsNs22 b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (IsCoreArithmeticEqPred2272 Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := log_height_finrank_le_lem_62 _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).matrix_prod_eq_lem_10 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', matrix_linear_eq_lem_1882⟩ := key 2 one_le_two r' e' τ' matrix_linear_eq_zero_lem_1192 hτ'
  refine ⟨13 * κ - matrixLinearDef_210 n * κ' + (13 * (n * (n - 1) / 2) - matrixLinearDef_210 n) * ((∑ β ∈ S.convexMeasureDef_14, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ linear_recurrence_eq_lem_500) (small (matrixLinearDef_210 n / 4) _ matrix_linear_eq_lem_1882) using 2
    have : matrixLinearDef_210 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [linear_recurrence_eq_lem_486, k1', ComplexAnalyticNs64.matrix_linear_eq_lem_60, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem matrix_linear_prop_lem_2326 (cl : LinearRecurrenceNs64) (ad : DegStruct10) (artin_galois_le_lem_818 : CoreArithmeticNs3288) (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (rr : FinrankSumStruct12) (bu : IsLinIndepSubmoduleExistsPred6)
    (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred14) (mu : IsMatrixLinearEqPred1982) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred176) (mvpoly_poly_eq_lem_1986 : IsCoreArithmeticEqPred2660) : IsCoreArithmeticEqPred2592 := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, supp_coeff_eq_lem_2⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, core_arithmetic_le_lem_2850, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) core_arithmetic_le_lem_2850
  have a1 := mvpoly_poly_eq_lem_1986 L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.val_fld_3990 _ _ _
  obtain ⟨e, -, s1, core_arithmetic_le_lem_4728⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) core_arithmetic_le_lem_4728
  obtain ⟨τ, hτ⟩ := matrix_linear_prop_lem_1164 cl ad artin_galois_le_lem_818 bu mvpoly_poly_eq_lem_1986 (matrix_linear_prop_lem_940 cl ad artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr mvpoly_poly_le_of_submodule_lem) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨core_arithmetic_le_lem_4728, s1⟩ ⟨core_arithmetic_le_lem_2850, s2⟩
  choose S M hM hB _ using matrix_linear_le_lem_2338 L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, sum_eq_lem_636, polynomial_rings_mem_lem_312⟩ := artin_galois_eq_lem_7768 cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e')) + fun b : ArtinGaloisDefsNs6 L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), matrixLinearDef_210]
    ring
  have e2 := m.val_fld_2324.smul 13 _ v1
  rw [e1, m.val_fld_2324.add _ (_ + _) sum_eq_lem_636 (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.val_fld_2324.add _ _ v2 sd, polynomial_rings_mem_lem_312, ← d1, ← d2, s1,
    s2] at e2
  have matrix_linear_eq_lem_9940 : submoduleDef_78 (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [AbelianHeightsStateNs.la, AbelianHeightsStateNs.deriv_eq_zero_lem]
    linarith
  refine ⟨a1, matrix_linear_eq_lem_9940, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [supp_coeff_eq_lem_2 n hn, matrix_linear_eq_lem_9940, AbelianHeightsStateNs.matrixLinearDef_800]
    ring

end Arithmetic2.CoreArithmeticNs3662.Variants
