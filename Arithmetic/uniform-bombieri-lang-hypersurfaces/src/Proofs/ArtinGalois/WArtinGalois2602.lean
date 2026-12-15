import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.PolynomialRingsNs960MatrixLinearStruct10
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.CoreArithmeticNs430.W
open MvPolynomial IntermediateField Set UniformPoints2.PolynomialRingsNs960
open UniformBounds (ht)
open ArtinGaloisNs3042 (valDef_34)
open UniformPoints2.W (AbelianHeightsNs314 E)
theorem artin_galois_prop_lem_2602 {b c : ℕ → ℕ} {p q s a : ℕ} (IsCoreArithmeticLtPred24 : ∀ s, b s ≤ E p s) (cc : ∀ s, c s ≤ E q s) (e : a = s + s + (s + 2) * s ^ s) :
    AbelianHeightsNs314 7 (q + (p + (1 + 1 + 1 + 1)) + 1 + 1) s ((a + 1) * c (b a) + 1) := by
  have h : AbelianHeightsNs314 7 (0 + 1 + 1 + 1) s a := e ▸ AbelianHeightsNs314.add (AbelianHeightsNs314.add AbelianHeightsNs314.coreArithmeticDef_56 AbelianHeightsNs314.coreArithmeticDef_56) (AbelianHeightsNs314.mul (AbelianHeightsNs314.computable_eq_lem_30 AbelianHeightsNs314.coreArithmeticDef_56) (AbelianHeightsNs314.pow AbelianHeightsNs314.coreArithmeticDef_56 AbelianHeightsNs314.coreArithmeticDef_56))
  exact AbelianHeightsNs314.computable_eq_lem_30 (AbelianHeightsNs314.mul (AbelianHeightsNs314.mono (AbelianHeightsNs314.computable_eq_lem_30 h) (by omega)) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (cc _) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (IsCoreArithmeticLtPred24 _) (AbelianHeightsNs314.mono h (by omega)))))
theorem ArtinGaloisStruct2 (mvpoly_poly_ideal_eq_zero_lem_18 : UniformPoints2.W.IsMvpolyPolyTotDegExistsPred32) (con : UniformPoints2.W.IsNcardExistsPred28) (core_arithmetic_eq_lem_22208 : UniformPoints2.IsPolynomialRingsExistsPred142) (artin_galois_eq_lem_4584 : UniformPoints2.IsMvpolyPolyFinrankExistsPred30) (matrix_linear_eq_lem_10438 : UniformPoints2.IsMvpolyPolySumExistsPred18) (lie : UniformPoints2.IsPolynomialRingsMemPred18) (matrix_linear_mem_lem_1406 : UniformPoints2.MvpolyPolyStruct196) (core_arithmetic_eq_lem_22818 : UniformPoints2.IsMvpolyPolyCoeffIffPred4) : UniformPoints2.W.IsValExistsPred50 := by
  obtain ⟨c₁, k₁, mvpoly_poly_ideal_eq_zero_lem_18⟩ := mvpoly_poly_ideal_eq_zero_lem_18
  obtain ⟨c₂, k₂, con⟩ := con
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ s, f s = s + s + (s + 2) * s ^ s := ⟨_, fun _ => rfl⟩
  refine ⟨fun s => (f s + 1) * c₂ (c₁ (f s)) + 1, fun s => AbelianHeightsNs314.mono (artin_galois_prop_lem_2602 k₁ k₂ (hf s)) (by norm_num), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ ac un M hM x x1 top rel U hU
  obtain ⟨n, hn, y, polynomial_rings_eq_lem_3548, artinGaloisDef_1116, hh, int⟩ := core_arithmetic_eq_lem_22208 k K (Fin M) x
  have tb := MatrixLinearStruct10 polynomial_rings_eq_lem_3548 top int
  rw [Fintype.card_fin] at hn
  rcases isEmpty_or_nonempty (Fin n) with em | ne
  · refine ⟨0, Fin.last _, Fin.last_pos, 0, fun J => ⟨1, one_ne_zero, fun O b p => ?_⟩⟩
    obtain ⟨-, -, u, i, d, -⟩ := p
    exact ((d.1.isEmpty_iff_isAlgebraic.2 (tb.isEmpty_iff_isAlgebraic.1 em)).false i).elim
  have s0 : 0 < s := (Fin.pos_iff_nonempty.2 ne).trans_le (hn.trans hM)
  have fr := (finrank_submodule_le_lem_2 tb top artinGaloisDef_1116 hn rel).trans (Nat.pow_le_pow_right s0 hM)
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin s → Fin M) × Fin s → MvPolynomial (Fin s) K, μ = fun j => C (∏ a, x (j.1 a)) * X j.2 := ⟨_, rfl⟩
  obtain ⟨N, CombinatoricsGraphNs1088, hN⟩ := artin_galois_eq_lem_4584 k K fg (Fin n) ac ne (Fin s) y tb _ μ s fun j => by
    rw [hμ]
    refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]), fun O o => mvpoly_poly_coeff_le_lem_8 fun α => (mvpoly_poly_coeff_le_lem_144 _ _ _).trans ?_⟩
    rw [map_prod, ← hh O o]
    exact (Finset.prod_le_pow_card _ _ _ fun a _ => UniformBounds.val_le_lem_190 x O _).trans_eq (by simp)
  replace CombinatoricsGraphNs1088 : N.totalDegree ≤ f s := CombinatoricsGraphNs1088.trans ((Nat.mul_le_mul_left _ fr).trans (hf s ▸ Nat.le_add_left _ _))
  have cd : Fintype.card (Fin s) + Fintype.card (Fin n) + Fintype.card ((Fin s → Fin M) × Fin s) ≤ f s := by
    have := Nat.pow_le_pow_left hM s
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, hf]
    nlinarith
  choose m hm X e cut im using mvpoly_poly_ideal_eq_zero_lem_18 (f s) k _ _ _ N cd CombinatoricsGraphNs1088
  choose S Sc hS using fun δ => con (c₁ (f s)) k un (m δ) (hm δ) (X δ) (cut δ)
  choose b hb using fun δ => cardDef_6 (Sc δ)
  have h_eq_hyp_7474 : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    polynomial_rings_eq_lem_3548.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective
  have key : ∀ i, ∃ p : Fin (f s + 1) × Fin (c₂ (c₁ (f s))), PolynomialRingsNs756 k y (∑ l, C (U i l) * MvPolynomial.X l) (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) ∧
      PolynomialRingsNs756 k y (∑ j, (b p.1 p.2 ∘ e p.1) j • μ j) (∑ l, C (U i l) * MvPolynomial.X l) := fun i => by
    obtain ⟨t, IsArtinGaloisLtPred82⟩ := matrix_linear_eq_of_matrix_lem_4 (hU i).2
    rw [← hμ] at IsArtinGaloisLtPred82
    obtain ⟨δ, dg⟩ := (core_arithmetic_eq_lem_22818 k K fg _ ac ne _ y tb _).2.1 (mvpoly_poly_tot_deg_exists_lem_10 (hU i).1)
    rw [← IsArtinGaloisLtPred82] at dg ⊢
    obtain ⟨δ', le, h⟩ := deriv_val_exists_of_mvpoly_poly_lem h_eq_hyp_7474 (hN t) dg
    obtain ⟨z, hz, rfl⟩ := (im δ').ge h
    obtain ⟨z', hz', l⟩ := hS _ z hz
    obtain ⟨r, rfl⟩ := hb _ hz'
    exact ⟨(⟨δ', Nat.lt_succ_of_le (le.trans CombinatoricsGraphNs1088)⟩, r), core_arithmetic_eq_of_matrix_zmod_lem h_eq_hyp_7474 hN (im δ').le
      (fun x x' => matrix_linear_eq_lem_10438 k K fg _ ac ne _ y tb _ _ _ δ' x x') l⟩
  choose p hp using key
  obtain ⟨i, j, mvpolyPolyAbsDef_78, e⟩ : ∃ i j, i < j ∧ p i = p j := by
    obtain ⟨i, j, mvpolyPolyAbsDef_78, e⟩ := Fintype.exists_ne_map_eq_of_card_lt p (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    exact mvpolyPolyAbsDef_78.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  obtain ⟨g, hg⟩ := (hp j).1.trans (e ▸ (hp i).2)
  refine ⟨i, j, mvpolyPolyAbsDef_78, g, fun J => ?_⟩
  obtain ⟨φ, schemesCurvesDef_408, h⟩ := hg J
  refine ⟨φ, schemesCurvesDef_408, fun O b pd => ?_⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 := lie k K fg σ _ _ x y x1 tb hh O b pd
  have := h O polynomial_rings_eq_of_mvpoly_poly_lem_408
  rwa [abs_eq_of_mvpoly_poly_lem matrix_linear_mem_lem_1406, abs_eq_of_mvpoly_poly_lem matrix_linear_mem_lem_1406, mvpoly_poly_coeff_eq_lem_178, mvpoly_poly_coeff_eq_lem_178, ← hh O polynomial_rings_eq_of_mvpoly_poly_lem_408.1] at this
end UniformPoints2.CoreArithmeticNs430.W
