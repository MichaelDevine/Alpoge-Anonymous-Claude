import Proofs.CoreArithmetic.MixedShimuraBoundsAbsSumExists
import Proofs.MatrixLinear.DMatrixLinearExists
import Proofs.CoreArithmetic.SAbsLe1282
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs64
open Matrix Module PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.D
open PureShimura.MatrixLinearNs806.MatrixLinearNs812 (core_arithmetic_le_lem_14 matrix_linear_exists_lem_520 MatrixLinearNs1644 ArtinGaloisFramesNs)
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 combinatoricsGraphDef_32 toR ConvexMeasureNs1494)
open PureShimuraBounds (MatrixLinearNs1282)
open CoreArithmeticNs1418 (E Le)
open ArtinGaloisNs298.S (ad core_arithmetic_le_lem_90 core_arithmetic_eq_lem_16174)
attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436

theorem det_ne_zero_of_has_deriv_deriv_lem (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → ConvexMeasureNs1494 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → ConvexMeasureNs1494 (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 complexAnalyticDef_38
  refine ⟨mvpoly_poly_coeff_eq_lem_76 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, abelianHeightsDef_260, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ complexAnalyticDef_128 a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (complexAnalyticDef_66 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le linear_recurrence_eq_lem_486) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem card_eq_lem_578 (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) {D D' E : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : matrixLinearDef_768 E.n) y y', η.1 = MatrixLinearNs806.matrixLinearDef_486 e P.1 P'.1 → D.PolynomialRingsNs6 P c y → D'.PolynomialRingsNs6 P' c y' → 
      E.PolynomialRingsNs6 η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (MatrixLinearNs806.card_abs_prod_le_lem e y y') := by
  have k := det_ne_zero_of_has_deriv_deriv_lem (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, MatrixLinearNs806.card_abs_prod_le_lem e χ χ', k e _ _ _ e.surjective
    ((funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e χ χ' ∘ e = _).symm ▸ ((witt_subspace_eq_lem_2272 _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := abs_exists_lem_418 e u
  obtain ⟨v, v', rfl⟩ := abs_exists_lem_418 e v
  have t : ∀ (A : CoreArithmeticNs1920 D.n ℝ) B, (MatrixLinearNs806.matrixLinearDef_486 e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, matrix_linear_eq_lem_4802]
  rw [(funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e u u' ∘ e = _), (funext matrix_linear_eq_lem_11444 : MatrixLinearNs806.card_abs_prod_le_lem e v v' ∘ e = _), fromBlocks_mulVec, matrix_linear_eq_lem_10708, q,
    MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_2328 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, matrix_linear_eq_lem_10708, matrix_linear_mem_lem_2632, h.1, abs_eq_lem_874,
    MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, t]
  ring
theorem card_abs_exists_lem_22 (a : CoreArithmeticStruct268) {g : ℕ} {D : PolynomialRingsNs280} {b : Fin D.n → AbelianHeightsNs14 g ℤ} {π} (h : MatrixLinearNs1644 D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : matrixLinearDef_768 D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ absDef_314 g,
      ConvexMeasureNs1494 c₁ (MatrixLinearNs2372.matrixMatrixDef_250 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.PolynomialRingsNs6 P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := det_ne_zero_of_has_deriv_deriv_lem (Fin D.n) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := surj_exists_lem_8 h.toArtinGaloisFramesNs
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, core_arithmetic_le_lem_14, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.val_fld_214 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.val_fld_574 g).1 τ t).1)
  have j' : ∀ X : AbelianHeightsNs14 g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [matrix_linear_eq_lem_10708, matrix_linear_mem_lem_2632, matrix_linear_eq_lem_3458 h.toArtinGaloisFramesNs, matrix_linear_eq_lem_3458 h.toArtinGaloisFramesNs, h.matrix_linear_le_of_matrix_lem_2, h.matrix_linear_le_of_matrix_lem_2, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from tensorKronecker (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, matrix_linear_eq_lem_11198 (h.complexAnalyticDef_30 _), J_transpose, MatrixLinearNs2372.matrixMatrixDef_250, h.artinGaloisDef_132 τ t]
  rw [h.artinGaloisDef_132 τ t] at j
  generalize core_arithmetic_le_lem_14 ℝ b (π τ) = Y at *
  generalize core_arithmetic_le_lem_14 ℝ b (_ *ᵥ u) = A
  generalize core_arithmetic_le_lem_14 ℝ b (_ *ᵥ v) = B
  have linear_recurrence_eq_lem_486 := congrArg (fun X => (A * (X * B)).trace) j
  have linear_recurrence_eq_lem_500 := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
  linear_combination (-(g : ℝ) - 1) * (linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500)

theorem abs_iff_lem_196 {n x : ℕ} (P : matrixLinearDef_768 n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : MatrixLinearNs1282 (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem polynomial_rings_le_lem_834 {n x y : ℕ} {P : matrixLinearDef_768 n} (h : MatrixLinearNs1282 x P) (l : x ≤ y) : MatrixLinearNs1282 y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem abs_le_lem_1166 {D D' E : PolynomialRingsNs280} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : CoreArithmeticNs1920 D.n ℤ} {B : CoreArithmeticNs1920 D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |MatrixLinearNs806.matrixLinearDef_486 e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_eq_lem_4802]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem matrix_linear_le_lem_2050 (a : CoreArithmeticStruct268) (combinatoricsGraphDef_88 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) : IsPolynomialRingsLePred136 := by
  rintro g r ⟨D, CoreArithmeticNs3580, E', _, π, e, s, p⟩ R hg ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  dsimp only at *
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := s1.1
  have MatrixLinearNs1918 : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := MatrixLinearNs2372.combinatorics_graph_eq_lem_3918 g (1 / MatrixLinearNs2372.N.zmodZmodDef g) (by unfold MatrixLinearNs2372.N.zmodZmodDef; positivity) (E 1 R) (hR.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (ArtinGaloisNs298.S.abs_le_lem_1282 hR hg))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at c1
  obtain ⟨P₁, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := card_abs_exists_lem_22 a h c0
  have t := (combinatoricsGraphDef_88 g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 l)
  have n1 : Le 0 (E 3 R) 1 := .abelian_heights_le_lem_14
  have polynomial_rings_not_lem_24 : Le 0 (E 3 R) 2 := .abelian_heights_le_lem_14
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 hR (l.mono o))
  have g1 : MatrixLinearNs1282 (E 9 R) P₁ := polynomial_rings_le_lem_834 (abs_iff_lem_196 (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := witt_subspace_eq_lem_336 k i
    obtain ⟨Q, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := witt_subspace_eq_lem_3180 i p q
    rw [MatrixLinearNs806.MatrixLinearNs812.matrix_linear_eq_lem_12418] at core_arithmetic_le_lem_2942
    have := (norm_le_lem_130 R (algebraMap ℚ ℂ (b i p q)) ⟨Q, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ core_arithmetic_le_lem_2942).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (core_arithmetic_le_lem_90 (A s2.2.1.1).core_arithmetic_eq_lem_178 (core_arithmetic_eq_lem_16174 (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := polynomial_rings_le_lem_834 u (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) := (core_arithmetic_le_lem_90 (ad (A hg) (A hg)) (ad (A hg) (A hg))).core_arithmetic_le_lem_78 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin CoreArithmeticNs3580.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).core_arithmetic_le_lem_78 (by simp)
  have nu := up (core_arithmetic_le_lem_90 (core_arithmetic_le_lem_90 (core_arithmetic_eq_lem_16174 (Le.coreArithmeticDef_56 (j := 0) le_rfl) polynomial_rings_not_lem_24) (core_arithmetic_le_lem_90 (ad (core_arithmetic_le_lem_90 polynomial_rings_not_lem_24 (A hg)) polynomial_rings_not_lem_24) (ad (core_arithmetic_eq_lem_16174 cg polynomial_rings_not_lem_24) n1))) (ad (core_arithmetic_eq_lem_16174 ce polynomial_rings_not_lem_24) n1)) (by norm_num)
  have core_arithmetic_le_lem_1308 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 3 R
  have k := fun c c0 => card_eq_lem_578 a.G.f.val_fld_214 p (c := c) c0 P₁ P ⟨MatrixLinearNs806.matrixLinearDef_486 e P₁.1 P.1, MatrixLinearNs806.matrixLinearDef_486 e P₁⁻¹.1 P⁻¹.1,
    by rw [MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, P₁.mul_inv, P.mul_inv, MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1240], by rw [MatrixLinearNs806.CoreArithmeticNs170.core_arithmetic_eq_of_matrix_lem_746, P₁.inv_mul, P.inv_mul, MatrixLinearNs806.CoreArithmeticNs170.matrix_eq_lem_1240]⟩ (π (OptimalSubvarieties.tau_2 x.1)) x.2 rfl
  replace core_arithmetic_exists_lem_182 := core_arithmetic_exists_lem_182 _ t.1 (k₁ _ t).1
  have val_fld_3436 := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) = y at *
  generalize Fintype.card (Fin CoreArithmeticNs3580.n ⊕ Fin D.n) = z at *
  have CoreArithmeticNs3418 : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have CoreArithmeticNs1878 : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨abs_le_lem_1166 e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, abs_le_lem_1166 e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    polynomial_rings_prop_lem_1074 a (by positivity) ?_ (k _ c2 (polynomial_rings_prop_lem_1074 a c2 ?_ core_arithmetic_exists_lem_182) (polynomial_rings_prop_lem_1074 a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast core_arithmetic_le_lem_1308.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end MixedShimuraBounds.PolynomialRingsNs64
