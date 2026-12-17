import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace23
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe
set_option autoImplicit false

namespace AuxNs6005.AuxNs6154
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs5267 AuxNs3482
attribute [local irreducible] AuxNs3482.aux_sym_8248
noncomputable section
variable {M κ δ k G : ℕ} {D : aux_sym_9860 M κ δ} {L : Type} [Field L] [Algebra aux_sym_7787 L] {x : Fin (M + 1) → L}

theorem top (ok : D.AuxNs149 k G) (hx : aux_sym_407 aux_sym_7787 x = D.I) : aux_sym_10004.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  aux_sym_10004.K.aux_iff_lem_2.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := aux_sym_7787)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem aux_sym_4572 (ok : D.AuxNs149 k G) (hx : aux_sym_407 aux_sym_7787 x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, aux_sym_6695, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l aux_sym_7933 z => aux_sym_7933 ((aeval_X (R := aux_sym_7787) p l).symm.trans
    (aux_sym_6695 (hx.le ((aeval_X (R := aux_sym_7787) x l).trans z))))
theorem mvpoly_aeval_ne_zero_lem_47 (ok : D.AuxNs149 k G) (hx : aux_sym_407 aux_sym_7787 x = D.I) (aux_sym_5862 : AuxNs5404.Top aux_sym_7787 x) : ∃ Δ : AuxStruct153 M aux_sym_7787, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over aux_sym_7787 O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : AuxStruct153 M aux_sym_7787, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, aux_sym_7167, aux_sym_4350⟩ := aux_sym_10004.K.aux_lem_44 (k := aux_sym_7787) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := aux_sym_10004.K.AuxNs76.aux_lem_16342 (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := aux_sym_10004.K.AuxNs76.aux_lem_12966 (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, aux_sym_1252, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) aux_sym_4350
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (aux_sym_216 aux_sym_5862 Subtype.val aux_sym_7167 aux_sym_4350 r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((aux_sym_1252 j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q aux_sym_10135 => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) aux_sym_10135).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.aux_decl_256 (aux_le_lem_4708 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.aux_sym_373 (hk 0)).aux_sym_224 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact aux_decl_769 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem aux_sym_8622 : auxDef_12252 := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := aux_sym_10583.D.aux_sym_296 D.prime
  have hx := AuxNs5404.aux_eq_lem_10676.trans h₁
  have aux_sym_5862 := AuxNs5404.aux_lem_14863 (k := aux_sym_7787) (x := x₁)
  generalize AuxNs5404.up aux_sym_7787 x₁ = x at hx aux_sym_5862
  obtain ⟨l, xl⟩ := aux_sym_4572 ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (aux_sym_407 aux_sym_7787 x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := mvpoly_aeval_ne_zero_lem_47 ok hx aux_sym_5862
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := aux_sym_5862.alg_hom_eq_lem_346 (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff aux_sym_7787 _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := AuxNs5404.mem_of_alg_hom_lem_11 (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (AuxNs5404.aux_sym_7997 x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := AuxNs5404.aux_eq_lem_8900 (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : aux_sym_7787)).infinite_compl.image (algebraMap aux_sym_7787 _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := aux_sym_5862.aux_sym_226 hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, aux_sym_5862.eq_of_alg_hom_lem_69 hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← coeff_eq_of_mvpoly_lem_22, ← coeff_eq_of_mvpoly_lem_22, map_mul, poly_eq_lem_87 (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← AuxNs5404.coeff_aeval_eq_of_mvpoly_lem_6 A, this, Polynomial.coeff_C_mul, AuxNs5404.coeff_aeval_eq_of_mvpoly_lem_6, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end AuxNs6005.AuxNs6154
