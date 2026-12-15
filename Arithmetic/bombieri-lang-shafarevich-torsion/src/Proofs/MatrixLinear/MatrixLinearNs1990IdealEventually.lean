import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs1990PolynomialRingsEq

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.E.MatrixLinearNs1990
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → CombinatoricsGraphNs8 N k} {G' : J' → CombinatoricsGraphNs8 N k}
omit [Fintype J] [Fintype J'] in
theorem ideal_eventually_lem (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (CombinatoricsGraphNs8 N k) _ (e (Submodule.subset_span hf))
theorem matrix_linear_eq_of_submodule_lem (o : CoreArithmeticNs14) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : IsSubmoduleMemPred2 n d a b G) : IsSubmoduleMemPred2 n d a b G' := by
  have g : gen G' = gen G := le_antisymm (ideal_eventually_lem e.le) (ideal_eventually_lem e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end ProjectiveVarieties.E.MatrixLinearNs1990

namespace ProjectiveVarieties.E
open MatrixLinearNs1990
theorem matrix_linear_eq_lem_13318 : CoreArithmeticNs14 → PolynomialRingsStruct458 → Irred → CoreArithmeticNs172 → IsArtinGaloisIffPred110 → IsSubmoduleIffPred38 → IsArtinGaloisIffPred102 → IsArtinGaloisIffPred82 := by
  intro o _ complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_eq_of_matrix_lem_476 h_step_hyp_46544 h_step_hyp_49204 h_step_hyp_46660 s N n d a b G hG
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := o.idealMatrixDetDef s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 core_arithmetic_ne_zero_lem_70)
  have eq : idealMatrixDetDef G ≠ 0 → Submodule.span ℂ (Set.range (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (matrix_linear_le_lem_512 α j)))
  have polynomial_rings_eq_of_matrix_lem_166 := (o.matrixSumMatrixDef_20 s N ℂ (idealMatrixDetDef G)).2.2.2.2.2.2.1
  constructor
  · intro polynomial_rings_eq_lem_2166 e
    obtain ⟨⟨-, matrix_linear_le_lem_2338, e₀, γ, cn⟩, nm⟩ := matrix_linear_eq_of_submodule_lem o (eq polynomial_rings_eq_lem_2166.ne).symm hG polynomial_rings_eq_lem_2166.nice
    have finrankDef_12 := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 s N n d a b ℂ _ polynomial_rings_eq_lem_2166
    rw [polyIdealPrimeDef, le_antisymm (ideal_eventually_lem le) (ideal_eventually_lem (eq polynomial_rings_eq_lem_2166.ne).ge)] at finrankDef_12
    obtain ⟨x, hx⟩ : ∃ x, ArtinGaloisNs2186 (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 polynomial_rings_eq_lem_2166.ne
      have := (Finset.mem_filter.1 (polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420 hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne polynomial_rings_eq_lem_2166.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨polynomial_rings_eq_lem_2166.pos, nN⟩, hG, fun Y z => ?_, (h_step_hyp_46544 N d ℂ _ G hG _).1 matrix_linear_le_lem_2338 e, (h_step_hyp_49204 N d ℂ _ G hG _ matrix_linear_le_lem_2338).2 nm e,
      fun h => (h_step_hyp_46660 N d ℂ _ G hG n a b e nN matrix_linear_le_lem_2338).2 (core_arithmetic_eq_of_matrix_lem_476 N n d a b ℂ _ G hG finrankDef_12 e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := polynomial_rings_eq_lem_2166.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (polynomial_rings_eq_of_matrix_lem_166 Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : idealMatrixDetDef G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [derivSumMatrixDef])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have matrix_linear_le_lem_2338 := (h_step_hyp_46544 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (artinGaloisDef_1548 (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.prop_fld_1726 N ℂ _ ℂ (artinGaloisDef_1548 (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (artinGaloisDef_1548 (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := matrix_linear_le_lem_2338 K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (h_step_hyp_46660 N d ℂ _ G hG n a b e nN matrix_linear_le_lem_2338).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ((o.gen N ℂ _ (artinGaloisDef_1548 (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(witt_subspace_eq_lem_336 j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, core_arithmetic_exists_lem_182⟩)
    refine ⟨d0, ne, p1, p2, ?_, matrix_linear_eq_of_submodule_lem o (eq ne) (((o.mvpoly_poly_log_height_le_lem_8 s N d).2 ℂ _ p1).1) ⟨⟨hG, matrix_linear_le_lem_2338, e, cn⟩, (h_step_hyp_49204 N d ℂ _ G hG _ matrix_linear_le_lem_2338).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine polynomial_rings_eq_lem_4394 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (idealMatrixDetDef G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (polynomial_rings_eq_of_matrix_lem_166 _ (fun _ => α) r).trans (hy α))) r.1) r.2
end ProjectiveVarieties.E
