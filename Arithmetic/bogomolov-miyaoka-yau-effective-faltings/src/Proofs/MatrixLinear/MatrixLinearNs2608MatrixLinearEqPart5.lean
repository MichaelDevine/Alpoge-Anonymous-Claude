import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem matrix_linear_eq_lem_1286 : IsMatrixLinearEqPred1082 := by
  intro PolynomialRingsNs712 K matrixLinearDef_1292 L Ω F _ _ _ _ _ _ t ht X b S M hP n E hE q hq core_arithmetic_eq_lem_15176
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hM := K.fill L Ω F t ht X b S M hP
  by_cases q0 : q = 0
  · rw [show M.norm_le_lem_972 X n q = 0 from funext fun i => by simp [q0, ComplexAnalyticNs64.norm_le_lem_972, hP.toCoreArithmeticNs1792.core_arithmetic_eq_zero_lem_278]]
    exact zero_mem _
  choose a1 a2 a3 u u0 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun β => matrixLinearDef_1292 L Ω F t ht X b S M hP β n q
  have sg := (K.skel L S).2.2.1
  have low : ∀ β x, M.Over x β → 0 ≤ x.nat_deg_exists_lem (q * M.gen X β ^ n) + E x := fun β x hx => by
    have := (x.matrix_linear_iff_lem_570 q0).1 ((artin_galois_iff_lem_136 cl).1 hq x)
    rw [a3 β q0 x hx]
    omega
  have PolynomialRingsNs1206 : ∀ β ∈ S.convexMeasureDef_14, ∀ x, M.Over x β → E x = 0 := fun β hβ x hx =>
    by_contra fun c => hE x c (hx.elim (· ▸ hβ) (· ▸ S.artin_galois_ne_zero_lem_92.2 hβ))
  have mem : ∀ β ∈ S.convexMeasureDef_14, q * M.gen X β ^ n ∈ M.CoreArithmeticNs16 β := fun β hβ =>
    ⟨fun x hx => Or.inr (by simpa [PolynomialRingsNs1206 β hβ x hx] using low β x hx), a1 β ▸ core_arithmetic_eq_lem_15176 _, a2 β ▸ core_arithmetic_eq_lem_15176 _⟩
  have IsPolynomialRingsIffPred48 : ∀ β : S.CoreArithmeticNs3758, M.norm_le_lem_972 X n q β.1 ≠ 0 → M.red β.1 (q * M.gen X β ^ n) ≠ 0 ∧
      β.2.nat_deg_exists_lem (M.red β.1 (q * M.gen X β ^ n)) =
        β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1) + n * ((S.X β.1).K β.2 + S.matrixLinearDef_696 β.1 β.2) := fun β h => by
    have h1 := mul_ne_zero h (zpow_ne_zero n (sg β).1)
    rw [wittMvpolyPolyDef_84 β (core_arithmetic_eq_lem_15176 _), cl.val_eq_lem_308 _ _ _ _ _ h1 (u0 β), cl.val_eq_lem_308 _ _ _ _ _ h (zpow_ne_zero n (sg β).1),
      β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 (sg β).1, (sg β).2, u1, add_zero]
    exact ⟨mul_ne_zero h1 (u0 β), rfl⟩
  have polynomial_rings_eq_lem_1228 : ∀ β ∈ S.convexMeasureDef_14, β.2.val (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) = β.2.val (M.red β.1 (q * M.gen X β ^ n)) :=
    fun β hβ => by
      rw [← mul_div_cancel_right₀ (_ * _) (u0 β), ← wittMvpolyPolyDef_84 β (core_arithmetic_eq_lem_15176 _),
        β.2.polynomial_rings_mem_lem_6 cl (hM.value β _ (mem β hβ)).1 (u0 β) (u1 β), core_arithmetic_eq_lem_20322 β hβ, div_one]
  refine Submodule.subset_span ⟨fun i => (artin_galois_iff_lem_136 cl).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
  · obtain ⟨abelianHeightsDef_526, e⟩ := IsPolynomialRingsIffPred48 ⟨i, P⟩ h0
    suffices 0 ≤ P.nat_deg_exists_lem (M.red i (q * M.gen X ⟨i, P⟩ ^ n)) + M.convex_measure_eq_lem_120 ⟨i, P⟩ E by
      rw [Finsupp.add_apply, Finsupp.smul_apply, M.sum_mem_lem_1014, smul_eq_mul]
      simp only [] at e
      linarith
    by_cases hβ : (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14
    · rw [M.supp_sum_eq_zero_lem fun x hx c => hE x (Finsupp.mem_support_iff.1 hx) (c ▸ hβ), add_zero]
      exact (P.matrix_linear_iff_lem_570 abelianHeightsDef_526).1 (hM.value _ _ (mem _ hβ)).1
    · have v1 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 (a1 ⟨i, P⟩ ▸ core_arithmetic_eq_lem_15176 i)).2 abelianHeightsDef_526
      replace low := low ⟨i, P⟩
      generalize q * M.gen X ⟨i, P⟩ ^ n = a at *
      have a0 : a ≠ 0 := fun h => by simp [h] at v1
      have e1 := hM.slope ⟨i, P⟩ a 1 1 (by rwa [one_smul]) (by rwa [S.core_arithmetic_iff_lem_156.1 hβ, one_smul])
      have e2 := M.sum_mem_lem_2022 (core_arithmetic_eq_lem_300 Ω a) ⟨i, P⟩
      simp only [if_neg hβ, add_zero, supp_eq_lem cl.val_fld_6160 a0, one_smul] at e1 e2
      have matrix_linear_eq_lem_9940 : M.convex_measure_eq_lem_120 ⟨i, P⟩ (core_arithmetic_eq_lem_300 Ω a + E) = M.convex_measure_eq_lem_120 ⟨i, P⟩ (core_arithmetic_eq_lem_300 Ω a) + M.convex_measure_eq_lem_120 ⟨i, P⟩ E :=
        Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
      rw [← e1, e2, ← matrix_linear_eq_lem_9940]
      refine Finset.sum_nonneg fun x _ => ?_
      simp only [Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 a0]
      split_ifs with c
      exacts [low x (Or.inl c), le_rfl]
  · have hβ' := S.artin_galois_ne_zero_lem_92.2 hβ
    rw [polynomial_rings_eq_lem_1228 β hβ, polynomial_rings_eq_lem_1228 _ hβ', hM.combinatorics_graph_eq_lem_5750 b.2.1 (mem β hβ), ← Place.val_eq_of_prime_spectrum_ideal_lem _ cl _ (hM.value _ _ (mem _ hβ')).1,
      ← (matrix_linear_eq_lem_886 hM (core_arithmetic_eq_lem_21184 _) (mem _ hβ').2.1).2, (K.val_fld_974 L Ω F t ht X b S M hP β hβ).1, Algebra.smul_def,
      map_zpow₀, map_zpow₀, mul_left_comm, ← mul_zpow]
    simp

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
