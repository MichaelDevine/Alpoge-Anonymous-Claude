import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.ArtinGalois.MatrixLinearNs2610MvpolyPolyDeriv
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs6MvpolyPolyLe
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs2610
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
noncomputable section
variable {M κ δ k G : ℕ} {D : PolynomialRingsNs2078 M κ δ} {L : Type} [Field L] [Algebra ArtinGaloisStruct462 L] {x : Fin (M + 1) → L}

theorem top (ok : D.ConvexMeasureSitesNs2 k G) (hx : polyIdealPrimeDef ArtinGaloisStruct462 x = D.I) : ArtinGaloisNs2890.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  ArtinGaloisNs2890.K.matrix_linear_iff_lem.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ArtinGaloisStruct462)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem artin_galois_exists_lem_382 (ok : D.ConvexMeasureSitesNs2 k G) (hx : polyIdealPrimeDef ArtinGaloisStruct462 x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, polynomial_rings_eq_lem_4420, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l convexMeasureDef_642 z => convexMeasureDef_642 ((aeval_X (R := ArtinGaloisStruct462) p l).symm.trans
    (polynomial_rings_eq_lem_4420 (hx.le ((aeval_X (R := ArtinGaloisStruct462) x l).trans z))))
theorem artin_galois_eq_of_tot_deg_val_lem (ok : D.ConvexMeasureSitesNs2 k G) (hx : polyIdealPrimeDef ArtinGaloisStruct462 x = D.I) (submoduleDef_184 : ArtinGaloisNs2462.Top ArtinGaloisStruct462 x) : ∃ Δ : ArtinGaloisNs1316 M ArtinGaloisStruct462, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over ArtinGaloisStruct462 O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : ArtinGaloisNs1316 M ArtinGaloisStruct462, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ArtinGaloisNs2890.K.sum_exists_lem (k := ArtinGaloisStruct462) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := ArtinGaloisNs2890.K.CombinatoricsGraphNs6.card_eq_lem_334 (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := ArtinGaloisNs2890.K.CombinatoricsGraphNs6.card_eq_lem_264 (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) core_arithmetic_eq_lem_9840
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (matrix_linear_prop_of_matrix_lem submoduleDef_184 Subtype.val mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((matrix_linear_le_lem_238 j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q core_arithmetic_eq_lem_23704 => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) core_arithmetic_eq_lem_23704).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.abelian_heights_le_lem_14 (hk 0)).core_arithmetic_le_lem_78 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact tensorLiouvilleDef_134 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem artin_galois_eq_lem_8180 : IsValExistsPred110 := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := ArtinGaloisNs3042.D.core_arithmetic_nonempty_lem D.prime
  have hx := ArtinGaloisNs2462.ideal_eq_lem_316.trans h₁
  have submoduleDef_184 := ArtinGaloisNs2462.artin_galois_eq_lem_4580 (k := ArtinGaloisStruct462) (x := x₁)
  generalize ArtinGaloisNs2462.up ArtinGaloisStruct462 x₁ = x at hx submoduleDef_184
  obtain ⟨l, xl⟩ := artin_galois_exists_lem_382 ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (polyIdealPrimeDef ArtinGaloisStruct462 x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := artin_galois_eq_of_tot_deg_val_lem ok hx submoduleDef_184
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := submoduleDef_184.artin_galois_eq_lem_8908 (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff ArtinGaloisStruct462 _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := ArtinGaloisNs2462.artin_galois_mem_lem_262 (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (ArtinGaloisNs2462.val_exists_lem_148 x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := ArtinGaloisNs2462.poly_eq_of_mvpoly_lem_94 (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : ArtinGaloisStruct462)).infinite_compl.image (algebraMap ArtinGaloisStruct462 _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := submoduleDef_184.tensorLiouvilleDef_6 hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, submoduleDef_184.artin_galois_eq_lem_2394 hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← poly_coeff_ne_zero_of_mvpoly_lem_2, ← poly_coeff_ne_zero_of_mvpoly_lem_2, map_mul, mvpoly_poly_coeff_eq_lem_96 (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← ArtinGaloisNs2462.mvpoly_poly_coeff_mem_lem_20 A, this, Polynomial.coeff_C_mul, ArtinGaloisNs2462.mvpoly_poly_coeff_mem_lem_20, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end MatrixLinearNs2554.MatrixLinearNs2610
