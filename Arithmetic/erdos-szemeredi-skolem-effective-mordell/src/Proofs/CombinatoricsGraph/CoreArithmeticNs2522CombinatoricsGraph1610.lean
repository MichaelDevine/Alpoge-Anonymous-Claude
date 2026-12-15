import Proofs.CombinatoricsGraph.CoreArithmeticNs2522NormEq378
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLt158
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsLog
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522AbsEq360
import Proofs.ComplexAnalytic.CombinatoricsGraphNs334AnalyticCoeffSum
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticMatrixPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CardLt10
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522SumEqCard

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

open CombinatoricsGraphNs334 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem CombinatoricsGraphNs850.combinatorics_graph_prop_lem_1610 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (hC : IsMatrixExistsPred220) (hB : IsMatrixNormNeZeroPred)
    (hE : IsAbsEqPred42) (h : CombinatoricsGraphNs850 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    LogHeightFinrankStruct6 g N M (abelianHeightsDef_44 (coreArithmeticDef_714 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine abelian_heights_prop_of_log_height_finrank_lem_2 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_step_hyp_61992 hχ hα hu hw => ?_
  have ha : CoreArithmeticNs22 M (core_arithmetic_eq_lem_118 M l) 0 := core_arithmetic_iff_lem_168.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := GaloisFinrankStruct hP hM h₂ hN ha χ
  have red : ∀ Ω, MatrixLinearNs1282 Ω → ∃ s ξ, matrixSumDef M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (mvpoly_poly_ideal_eq_zero_lem_10 Ω) = c • mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ ((δ s).absProdMatrixDef (matrixSumDef M ξ)) := fun Ω h_step_hyp_61992 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_step_hyp_61992
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_step_hyp_61992 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM (h.absDef_314 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.absDef_314 _ hF) ▸ h₃.matrix_linear_ne_zero_lem_232 hP h_step_hyp_61992 (h.absDef_314 _ hF)⟩
  have back : ∀ s Ω', MatrixLinearNs1282 Ω' → ∃ Ω, MatrixLinearNs1282 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ ((δ s).absProdMatrixDef Ω') = c • mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ (mvpoly_poly_ideal_eq_zero_lem_10 Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.matrix_linear_ne_zero_lem_232 (N := N) (a := core_arithmetic_eq_lem_118 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (MatrixStruct38 g N M) S (coreArithmeticDef_714 g M R) :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
      reduced := {ξ | matrixSumDef M ξ ∈ F}
      value := fun s ξ => mvpolyPolyAbsDef N M (core_arithmetic_eq_lem_118 M l) χ ((δ s).absProdMatrixDef (matrixSumDef M ξ))
      pos := by unfold coreArithmeticDef_714; positivity
      card_abs_ne_zero_lem_2 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      card_le_lem_416 := card.trans (by unfold coreArithmeticDef_714; omega)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => h.absDef_314 _ hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      combinatorics_graph_exists_lem_66 := fun s i => (abs_eq_lem_1094 hP hE hM h₂ hN ha i).mono (by unfold coreArithmeticDef_714; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.matrix_linear_ne_zero_lem_232 (N := N) (a := core_arithmetic_eq_lem_118 M l) (χ := χ) hP h₁ h₃
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h₃.1
        exact ⟨val_fld_48, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', val_fld_48, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', val_fld_48, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.val_fld_1818 _ hξ).shift hR (B := coreArithmeticDef_714 g M R) (by unfold coreArithmeticDef_714; omega) ht
        refine ⟨k.sumDef_8 (by positivity), fun s => (norm_le_lem_976 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.norm_le_lem_630 (a := core_arithmetic_eq_lem_118 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (coreArithmeticDef_1096 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ coreArithmeticDef_1726 g * coreArithmeticDef_1096 g M R ≤ coreArithmeticDef_714 g M R by unfold coreArithmeticDef_714; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ coreArithmeticDef_714 g M R := by unfold coreArithmeticDef_714; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_step_hyp_61992
  refine complex_analytic_eq_lem_84 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.absDef_314 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have sum_ne_zero_of_abs_lem : ∀ᶠ t : ℂ in 𝓝 0, MatrixLinearNs1282 (matrixSumDef M (ξ + t • v)) :=
      line.continuousAt.eventually (cont_abs_eq_lem_4.mem_nhds (by simpa using h.absDef_314 _ hξ))
    refine matrix_linear_ne_zero_lem_468 hM (h.combinatorics_graph_eq_zero_of_has_deriv_lem_2 (a := core_arithmetic_eq_lem_118 M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (matrix_linear_eq_lem_8514 v)
      (by simpa only [matrix_lt_lem_158] using sum_ne_zero_of_abs_lem) (fun b => ?_)
      (h.combinatorics_graph_ne_zero_lem_512 hP hA hC hM h₂ hN (h.absDef_314 _ hξ)) fun j => by simp only [← matrix_lt_lem_158]; exact hd j)
    have matrix_linear_eq_lem_6810 := (hE g M b none).choose_spec.1.analytic_coeff_sum_eq_lem cont_abs_eq_lem_4 _ sum_ne_zero_of_abs_lem.self_of_nhds
    refine (matrix_linear_eq_lem_6810.differentiableAt.comp 0 line).congr_of_eventuallyEq (sum_ne_zero_of_abs_lem.mono fun t ht => ?_)
    simp only [← matrix_lt_lem_158, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.norm_le_lem_644 (a := core_arithmetic_eq_lem_118 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, compact_abs_mem_of_matrix_lem hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.combinatorics_graph_ne_zero_lem_512 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem combinatorics_graph_eq_lem_2060 : IsComputableExistsPred72 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := core_arithmetic_le_lem_82
  refine ⟨N, fun g M => abelianHeightsDef_44 (coreArithmeticDef_714 g M (R g)), h₁, computable_eq_lem_1332.comp
    (computable_eq_lem_744 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.core_arithmetic_prop_lem_2978 core_arithmetic_eq_lem_21238 abs_eq_lem_796 h₃, fun M hM hN =>
    hF.combinatorics_graph_prop_lem_1610 core_arithmetic_eq_lem_21238 abs_eq_lem_796 core_arithmetic_eq_lem_9618 core_arithmetic_le_lem_2936 combinatorics_graph_eq_lem_328 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end CoreArithmeticNs2522
