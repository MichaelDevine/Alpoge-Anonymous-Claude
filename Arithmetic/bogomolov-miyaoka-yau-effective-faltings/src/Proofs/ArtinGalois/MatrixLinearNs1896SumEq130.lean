import Proofs.ArtinGalois.MatrixLinearNs1896CoreArithmetic8
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem sum_eq_lem_130 {J : Type} [Fintype J] (α : J →₀ ℕ) (j : J) :
    ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem artin_galois_eq_lem_1134 : IsArtinGaloisEqPred578 := by
  intro _ h_step_hyp_2216 h_step_hyp_25424 h_step_hyp_26900 h_eq_hyp_544 h_step_hyp_16018 h_step_hyp_21262 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S R hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := h_step_hyp_26900 L Ω K t x ht hx B hB F y hy
  choose abelianHeightsDef_260 complexAnalyticDef_38 q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using hW
  have n0 := (abelianHeightsDef_260 j₀).1
  obtain ⟨T, hT⟩ : ∃ T : J ⊕ J → Finset F, T = Sum.elim S R := ⟨_, rfl⟩
  have hW : ∀ j, ArtinGaloisNs1314 Ω S₀ (T j) := by rintro (j | j) <;> simp [hT, abelianHeightsDef_260, complexAnalyticDef_38]
  have matrix_linear_mem_lem_2576 : ∀ j, ArtinGaloisMemNs (T j) := fun j => (hW j).2.1
  obtain ⟨C, h_step_hyp_9172⟩ := h_eq_hyp_544 L Ω K t x ht hx B hB F y hy _ S₀ T hW
  have up : ∀ β a, ConvexMeasureNs74 L t y B (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ T β)) (fun _ : Unit => core_arithmetic_eq_of_matrix_lem_476 K S₀ T β) a → ∀ γ,
      ConvexMeasureNs74 L t y B (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ T (β + γ))) (fun _ : Unit => core_arithmetic_eq_of_matrix_lem_476 K S₀ T (β + γ)) (a + C * ∑ i, (γ i : ℝ)) := by
    intro β a h γ
    induction γ using artin_galois_prop_lem_2770 with
    | h0 => simpa using h
    | h γ j ih =>
      obtain ⟨ν, U, h1, h2, h3⟩ := ih
      obtain ⟨c, s, hs, k⟩ := h_step_hyp_9172 j
      rw [← add_assoc]
      obtain ⟨ν', U', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h_step_hyp_2216 L Ω t ht F ν U (LinearMap.mulLeft Ω s)
        (prods_2 S₀ T (β + γ + Finsupp.single j 1)) h1.1
      have hI : ArtinGaloisDegreeNs (poly_eq_lem_2 F (core_arithmetic_eq_of_matrix_lem_476 K S₀ T (β + γ + Finsupp.single j 1))) ν' U' := ⟨a1, fun b V hV ψ hψ hn => by
        obtain ⟨φ, m1, log_sum_prod_exists_lem, e, abelian_heights_eq_lem_2914, rfl⟩ := polynomial_rings_le_lem_1128 b ψ hψ hn
        refine (val_eq_lem_200 (Ω := Ω) _ V).2.1 _ ?_ _
          ((val_eq_lem_200 _).core_arithmetic_prop_lem_8 hV abelian_heights_eq_lem_2914 fun s hs => artin_galois_mem_lem_662 n0 matrix_linear_mem_lem_2576 _ hV.over hs)
        have val_fld_1812 : V.valuation (algebraMap F K φ) ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_of_matrix_lem_476 K S₀ T (β + γ)) V := h1.2 b V hV φ m1 log_sum_prod_exists_lem
        have val_fld_5106 : V.valuation (algebraMap F K s) ≤ matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (T j)) V := by
          rw [hs, map_sum]
          refine V.valuation.map_sum_le fun r _ => ?_
          rw [map_mul, map_mul, IsAbelianHeightsLePred24, ← IsScalarTower.algebraMap_apply]
          exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hV.over _))).trans (val_le_lem_96 (matrix_linear_mem_lem_2576 j) V r.2)
        change V.valuation (algebraMap F K (s * φ)) ≤ matrix_linear_le_lem_4 _ V
        rw [abs_lt_lem_486, core_arithmetic_le_lem_6606, map_mul, map_mul, mul_comm]
        exact mul_le_mul' val_fld_1812 val_fld_5106⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at h2 h3
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k _ _ rfl ν ν' U U' h1 h2 hI a2 a3
      refine ⟨ν', U', hI, by simpa using linear_recurrence_eq_lem_486, ?_⟩
      rw [sum_eq_lem_130]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      linarith
  obtain ⟨n, hn⟩ := (Set.finite_range fun j => ((q j).length : ℝ)).bddAbove
  have ex : ∀ α : J →₀ ℕ, ∃ (β γ : J ⊕ J →₀ ℕ) (z : List F), core_arithmetic_eq_of_matrix_lem_476 K S₀ T β = core_arithmetic_eq_of_matrix_lem_476 K S₀ S α ∧
      ∑ i, (γ i : ℝ) = ∑ i, (α i : ℝ) ∧ PolynomialRingsNs910 Ω z ∧ (z.length : ℝ) ≤ n * ∑ i, (α i : ℝ) ∧
      CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_of_matrix_lem_476 K S₀ T (β + γ)) (core_arithmetic_eq_lem_154 K S₀ + (0 + artinGaloisDef_1180 K z)) := fun α => by
    induction α using artin_galois_prop_lem_2770 with
    | h0 => exact ⟨0, 0, [], by simp [core_arithmetic_eq_of_matrix_lem_476, mono], by simp, by simp [PolynomialRingsNs910], by simp, fun V _ => by
        simp [core_arithmetic_eq_of_matrix_lem_476, mono, artin_galois_eq_zero_lem_518]⟩
    | h α j ih =>
      obtain ⟨β, γ, z, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := ih
      refine ⟨β + Finsupp.single (.inl j) 1, γ + Finsupp.single (.inr j) 1, z ++ q j, ?_, ?_, fun u hu => ?_, ?_,
        fun V hV => ?_⟩
      · rw [abs_lt_lem_486, abs_lt_lem_486, e1, hT]; rfl
      · rw [sum_eq_lem_130, sum_eq_lem_130, e2]
      · exact (List.mem_append.mp hu).elim (matrix_linear_eq_lem_9940 u) (witt_subspace_eq_lem_336 j u)
      · rw [sum_eq_lem_130, List.length_append]
        push_cast
        linarith [hn ⟨j, rfl⟩]
      · rw [← add_assoc, add_right_comm β, abs_lt_lem_486, abs_lt_lem_486, add_assoc, core_arithmetic_le_lem_6606, matrix_linear_eq_lem_8308 V hV, artin_galois_eq_lem_8302, hT,
          Sum.elim_inl, Sum.elim_inr, ← core_arithmetic_exists_lem_182 j V hV, ← core_arithmetic_le_lem_6606]
        congr 1; abel
  have hP : MatrixLinearProductsNs L t y B (core_arithmetic_eq_lem_154 K S₀ + 0) := by simpa [core_arithmetic_eq_of_matrix_lem_476, mono] using artin_galois_prop_lem_2722 h_step_hyp_25424 hL hW (.inl j₀) 0
  obtain ⟨C', hC'⟩ := h_step_hyp_21262 L Ω K t x ht hx B hB F y hy _ y hP (finrank_le_lem_198 hx hy)
  refine ⟨max (C + n) (C' - sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2), fun α ν U hI hr => ?_⟩
  obtain ⟨β, γ, z, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := ex α
  obtain ⟨ν₁, U₁, h1, h2, h3⟩ := up β (sum_eq_lem_42 Ω y B (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) (core_arithmetic_eq_of_matrix_lem_476 K S₀ S α) / 2 - submoduleDef_78 ν U)
    ⟨ν, U, e1 ▸ hI, by simpa [e1] using hr, by simp [e1]⟩ γ
  obtain ⟨ν₂, U₂, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h_step_hyp_16018 L Ω K t x ht hx B hB F y hy F Unit _ _ (artin_galois_eq_lem_850 (core_arithmetic_eq_lem_154 K S₀)) z 0 _ trivial matrix_linear_eq_lem_9940
    (fun _ => hP) ⟨ν₁, U₁, h1.statement_type_bridge matrix_linear_eq_lem_8308, by simpa only [matrix_linear_eq_lem_8308.matrix_linear_prop_of_mvpoly_poly_lem_16.core_arithmetic_le_lem_14 hB] using h2, by
      simpa only [matrix_linear_eq_lem_8308.matrix_linear_prop_of_mvpoly_poly_lem_16.sum_eq_lem_42 hB matrix_linear_eq_lem_8308.matrix_linear_prop_of_mvpoly_poly_lem_16] using h3⟩
  have linear_recurrence_eq_lem_844 := hC' 0 ν₂ U₂ (by simpa using linear_recurrence_eq_lem_486) (by simpa using linear_recurrence_eq_lem_500)
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero, e2, Nat.cast_zero, zero_mul, zero_add] at linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  have s0 : 0 ≤ ∑ i, (α i : ℝ) := by positivity
  nlinarith [le_max_right (C + n) (C' - sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2),
    mul_le_mul_of_nonneg_right (le_max_left (C + n) (C' - sum_eq_lem_42 Ω y B (core_arithmetic_eq_lem_154 K S₀) (core_arithmetic_eq_lem_154 K S₀) / 2)) s0]

end Arithmetic2.Parshin.MatrixLinearNs1896
