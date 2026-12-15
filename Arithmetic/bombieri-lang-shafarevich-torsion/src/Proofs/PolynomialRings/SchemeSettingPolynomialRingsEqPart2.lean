import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart64

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.SchemeSetting
open Arithmetic2.AbelianHeights MvPolynomial

theorem polynomial_rings_eq_of_mvpoly_poly_lem_852 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2 := by
  simp only [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem polynomial_rings_eq_lem_7436 : IsMatrixLinearEqPred172 := by
  intro artin_galois_prop_lem_1672 κ _ P h n A hP hA matrix_linear_mem_lem_1702 polynomial_rings_eq_lem_148 h_step_hyp_35612 x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := prime_eq_lem_94 κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, -, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := id hG
  have h_card_le_hyp_46 : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := matrix_linear_mem_lem_1702 fun i => 𝒢.coord (Fin.castLE hle i)
    refine artin_galois_eq_lem_10278 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0}) := by
    have h1 := (combinatorics_graph_eq_lem_1624 abs_ne_zero_lem_50 polynomial_rings_eq_lem_548
      d 𝒢.eqn 𝒢.matrix_linear_eq_lem_10600 g1 g2 coreArithmeticDef_2204 finrank_eq_lem_10).isPreconnected.image
      (fun p i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) p.1 p.2 / eval p.1 𝒢.matrix_linear_eq_lem_10600)
      (continuousOn_pi.2 fun i => (polynomial_rings_eq_of_mvpoly_poly_lem_852 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
        (fun i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem y) (eval y 𝒢.sep) / eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600) = y :=
      fun y hy h0 => funext fun i => by rw [← (matrix_linear_eq_lem_266 y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.combinatorics_graph_eq_of_finrank_lem y, eval y 𝒢.sep), ⟨h0, artin_galois_eq_lem_4184 y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := matrix_linear_eq_lem_11610 s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := h_step_hyp_35612 y hy (matrix_linear_eq_lem_266 y (h_card_le_hyp_46 hy) h0).1
    obtain ⟨O, hO, hsub⟩ := linear_recurrence_eq_lem_178 κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (artin_galois_prop_lem_1672 n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => h_card_le_hyp_46 (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.combinatorics_graph_eq_of_finrank_lem a) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine artin_galois_eq_lem_10278 𝒢.matrix_linear_eq_lem_10600 coreArithmeticDef_2204 ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (polynomial_rings_eq_lem_148 z hz' (matrix_linear_eq_lem_266 z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨h_card_le_hyp_46 ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact matrix_linear_ne_zero_lem_38 (subset_closure ((interior_subset matrix_linear_mem_lem_1776).resolve_right fun hn => hn hz.1))
  exact polynomial_rings_eq_lem_148 x (closure_minimal hsub isClosed_closure (polynomial_rings_eq_lem_5800 κ P h d 𝒢 hP hG hx)) hxh

end MatrixLinearNs2372.SchemeSetting
