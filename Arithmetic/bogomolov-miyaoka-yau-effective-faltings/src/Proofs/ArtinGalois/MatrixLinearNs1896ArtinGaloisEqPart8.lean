import Proofs.ArtinGalois.MatrixLinearNs1896CoreArithmetic8
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_of_sum_lem_22 {L Ω K F W σ : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra F K] [IsAlgClosed K] [AddCommGroup W] [Module K W] [Fintype σ] {o : artinGaloisDef_192 σ} {G : Finset W} {e : Basis σ K W}
    {M : σ → ArtinGaloisNs28 K} {E : ArtinGaloisNs28 K} {H : σ → Finset (σ →₀ F)} (h : ArtinGaloisNs2124 L Ω o G e M E H) (S₀ : Finset F) {m : ℕ}
    {α : σ →₀ ℕ} (hα : ∑ i, α i = m) :
    CombinatoricsGraphNs772 L Ω (mono M α + (core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • E)) (core_arithmetic_eq_of_matrix_lem_476 K S₀ (fun i => (H i).image (· i)) α) := fun V hV => by
  rw [add_left_comm, ← hα, ← sum_eq_lem_2134, core_arithmetic_eq_of_matrix_lem_476, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, convex_measure_eventually_lem_94, convex_measure_eventually_lem_94]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [(h i).2.2 V hV]

theorem artin_galois_eq_lem_9474 : IsMatrixExistsPred110 := by
  intro _ hG h_step_hyp_22306 h_step_hyp_38192 h_step_hyp_56998 h_le_hyp_4390 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy W σ _ _ _ o G e M hc hσ E H hH S₀ hW
  have := hx.closed
  obtain ⟨C, hC⟩ := h_le_hyp_4390 L Ω K t x ht hx B hB F y hy σ S₀ _ hW
  refine ⟨C, fun m I hI => ?_⟩
  obtain ⟨-, h⟩ := h_step_hyp_22306 L Ω K t x ht hx F W σ o G e M hc m I
  obtain ⟨polynomial_rings_eq_lem_148, hgr⟩ := h (core_arithmetic_eq_lem_154 K S₀ + (m : ℚ) • E)
  choose! φ p1 p2 core_arithmetic_ne_zero_lem_70 using h_step_hyp_38192 L Ω K t x ht hx F W σ o G e M hc E H hH S₀ (hW hσ.some).1 m I hI
  obtain ⟨g1, g2⟩ := artin_galois_eq_lem_8736 hG ht polynomial_rings_eq_lem_148 (I.biUnion fun α => (prods_2 S₀ (fun i => (H i).image (· i)) α).image (φ α))
    fun V hV s hs => by
      obtain ⟨α, hα, hs⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact p1 α hα r hr V hV
  let _ := idealDef_278 o I
  obtain ⟨ν', U', e1, e2, k, -⟩ := h_step_hyp_56998 L Ω K t x ht hx B hB F y hy _ I _ _ _ _ _ hgr g1
  have key := fun α : I => hC α.1 (ν' α) (U' α) ((k α).1.statement_type_bridge (artin_galois_eq_of_sum_lem_22 hH S₀ (hI α α.2).1)) fun s hs => by
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := g2 (φ α s) (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨α, α.2, Finset.mem_image_of_mem _ hs⟩))
    obtain ⟨matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (k α).2 _ witt_subspace_eq_lem_336 fun β hβ => p2 α α.2 s hs β hβ
    have : (lcoeff F α.1).restrictScalars Ω (φ α s) = s := core_arithmetic_ne_zero_lem_70 α α.2 s hs
    rw [this] at matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
    exact ⟨matrix_linear_ne_zero_lem_334, fun b => (core_arithmetic_exists_lem_1208 b).trans (core_arithmetic_exists_lem_182 b)⟩
  refine ⟨_, _, g1, ?_, ?_⟩
  · rw [e1]
    push_cast
    exact Finset.sum_congr rfl fun α _ => by rw [(key α).1, (artin_galois_eq_of_sum_lem_22 hH S₀ (hI α α.2).1).matrix_linear_prop_of_mvpoly_poly_lem_16.core_arithmetic_le_lem_14 hB]
  · have : C * (m + 1) * I.card = ∑ _α : I, C * (m + 1) := by simp [mul_comm]
    rw [e2, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have s := (artin_galois_eq_of_sum_lem_22 hH S₀ (hI α α.2).1).matrix_linear_prop_of_mvpoly_poly_lem_16
    have := (key α).2
    rw [s.sum_eq_lem_42 hB s, ← (hI α α.2).1]
    push_cast
    exact this

end Arithmetic2.Parshin.MatrixLinearNs1896
