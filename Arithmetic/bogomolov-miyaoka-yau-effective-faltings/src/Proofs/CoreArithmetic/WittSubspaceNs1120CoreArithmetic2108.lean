import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120

open scoped LaurentSeries

private theorem core_arithmetic_prop_lem_2108 {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsMarkedDisc g χ v ι μ) : IsDisc g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, core_arithmetic_eq_lem_15176, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, core_arithmetic_eq_lem_15176⟩

theorem core_arithmetic_eq_lem_23544 : IsPolynomialRingsEqPred756 := by
  intro g r ε B h F _ _ hr A S hA h_step_hyp_26672
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := h_step_hyp_26672 w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, polynomial_rings_eq_of_mvpoly_poly_lem_560, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => core_arithmetic_prop_lem_2108,
    fun v => (hν v).imp fun _ => core_arithmetic_prop_lem_2108, hfin, hsum⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
