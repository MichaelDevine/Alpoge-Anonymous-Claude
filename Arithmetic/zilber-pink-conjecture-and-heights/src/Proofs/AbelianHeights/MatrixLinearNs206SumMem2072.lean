import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticLe
import Proofs.ArtinGalois.PComplexAnalytic2
import Proofs.PolynomialRings.MatrixLinearNs796LogExistsPred24

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties Filter Topology
open MvPolynomial (aeval rename)
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 up abs_le_lem_1444)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494 CombinatoricsGraphNs978 MatrixLinearSizeNs derivDef_10 deriv_eq_lem_18 IsMvpolyPolyCoeffNeZeroPred WittSubspaceNs24 CardStruct)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open ArtinGaloisNs298.H (PolynomialRingsNs1400 mvpoly_poly_eq_lem_10 IsConvexMeasureExistsPred120 IsAbsExistsPred182 IsSumExistsPred114 IsBijExistsPred4 IsMvpolyPolyExistsPred92 IsFinrankLePred28 IsMatrixLinearExistsPred482)
variable {g r M : ℕ}

theorem sum_mem_lem_2072 {𝔲 : OptimalSubvarieties.Sub r} {ι : Type} (s : Finset ι) {χ : complexAnalyticDef_96 r → ℤ} {e : ι → complexAnalyticDef_96 r → ℤ} (n : ℤ) (a : ι → ℤ) (h : MatrixLinearNs2128 𝔲 χ)
    (he : ∀ i, MatrixLinearNs2128 𝔲 (e i)) : MatrixLinearNs2128 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem abelian_heights_iff_of_mvpoly_poly_lem {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem artin_galois_le_lem_2400 {R μ n : ℕ} (h_le_hyp_9428 : ContainsSpecialLinear R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : ArtinGaloisNs1088 (g + r)) :
    2 * Fintype.card (MatrixLinearNs774 M T × (tensorLiouvilleDef_74 g r M ⊕ CombinatoricsGraphNs978 r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ MatrixLinearNs1620 g r M (CombinatoricsGraphNs978 r ⊕ Fin n)) ≤ E 11 R ∧
    absDef_436 5 R ≤ E 11 R ∧ 2 * absDef_436 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × MatrixLinearNs1568 g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (absDef_436 5 R) := fun _ => le_rfl
  have b : Le 2 R (absDef_436 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [abs_le_lem_1444]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨matrix_linear_eq_lem_192 (k := 10) h_le_hyp_9428 ?_, up (matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 a.mono), up (matrix_linear_prop_of_surj_lem_4 h_le_hyp_9428 (Le.mul Le.abelian_heights_le_lem_14 b).mono), up le_rfl,
    up (matrix_linear_eq_lem_192 (k := 20) h_le_hyp_9428 ?_)⟩ <;>
  repeat' first | (apply Le.submoduleDef_8; with_reducible assumption) | (apply Le.coreArithmeticDef_56; with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.card_eq_lem_414 | apply Le.card_prop_lem_18 | apply Le.card_prop_lem_76 | apply Le.card_prop_lem_96 | apply Le.card_prop_lem_46 | apply Le.card_prop_lem_34)

attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436 in
theorem top (h0 : CardStruct) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (go : IsMatrixExistsPred246 7) (matrix_linear_le_lem_1748 : IsConvexMeasureExistsPred120) (mvpoly_poly_ideal_eq_zero_lem_10 : IsAbsExistsPred182) (matrix_exp_sum_le_lem : IsSumExistsPred114) (polynomial_rings_prop_of_mvpoly_poly_lem_412 : IsBijExistsPred4) (par : IsMvpolyPolyExistsPred92) (matrix_linear_eq_lem_3238 : IsFinrankLePred28)
    (inv : IsMatrixLinearExistsPred482) (tan : IsSubmoduleNeZeroPred) : IsMatrixLinearEqPred862 := by
  classical
  rintro core g M lv r 𝔲 D R scheme_eq_lem_284 μ hμ 𝒢 pr k k₁ _ _ a T IsPolynomialRingsEqPred1002 y t abs_mem_lem_412 rk matrix_linear_nonempty_lem_12 ⟨s, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ sum_le_lem_288 wt
  have hT : T ∈ absDef_574 g r := matrix_linear_nonempty_lem_12.1
  have IsMatrixLinearExistsPred124 : M ≤ R := (core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1.1
  have h_le_hyp_9428 : ContainsSpecialLinear R := lv.absProdDef_2.mono IsMatrixLinearExistsPred124
  have matrixDef_32 : g ≤ R := (Nat.le_add_right g r).trans scheme_eq_lem_284.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans scheme_eq_lem_284.1.2
  have h4 : 4 ∣ M := lv.core_arithmetic_le_lem_20 (by norm_num) (le_trans (by norm_num) ((ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : MatrixLinearNs774 M T, ∀ m ∈ s, OptimalSubvarieties.co M T (some m, c₀.1 (some m)) = OptimalSubvarieties.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((coreArithmeticDef_2492 g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg polynomial_rings_eq_lem_4406, if_neg ((polynomial_rings_eq_lem_3516 m hm).trans_ne polynomial_rings_eq_lem_4406), polynomial_rings_eq_lem_3516 m hm]
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩ := artin_galois_le_lem_2400 h_le_hyp_9428 matrixDef_32 rR IsMatrixLinearExistsPred124 hμ scheme_eq_lem_284.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, cont_eq_zero_lem⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 r R 𝔲 s h_le_hyp_9428 rR scheme_eq_lem_284.2.2.2 mvpoly_poly_eq_lem_1986
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R h_le_hyp_9428 scheme_eq_lem_284 μ 𝒢 c₀.1 pr
  have pp : ∀ χ, MatrixLinearNs2128 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have integrable_deriv_eq_of_cont_lem := fun c => artin_galois_mem_of_sum_prod_lem (fun e => inv g M lv r 𝔲 D R scheme_eq_lem_284 T hT k e abs_mem_lem_412 rk) c pp
  have cn := matrix_linear_eq_lem_7618 (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : MatrixLinearNs774 M T × (tensorLiouvilleDef_74 g r M ⊕ CombinatoricsGraphNs978 r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = mvpolyPolySuppDef_90 c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, integrable_deriv_eq_of_cont_lem j.1.1 j.2⟩, fun _ _ => rfl⟩
  have mvpolyPolyDef_1280 : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = artin_galois_eq_lem_56 M (c₀.1 none) (tau_2 T) b := fun b => by
    rw [hx, mvpolyPolySuppDef_90, Sum.elim_inl, cn, cn, artin_galois_eq_lem_56]
  have gt : ∀ (c : MatrixLinearNs774 M T) o b, (x (c, .inl (o, b)) : ℂ) = MatrixLinearSizeNs M (tau_2 T) b (coeff_exists_lem_24 T o) / MatrixLinearSizeNs M (tau_2 T) (c.1 o) (coeff_exists_lem_24 T o) :=
    fun c o b => (hx c _).trans (show OptimalSubvarieties.co M T (o, b) / OptimalSubvarieties.co M T (o, c.1 o) = _ by
      rw [complex_analytic_eq_lem_226 hT.1 o b, complex_analytic_eq_lem_226 hT.1 o (c.1 o), mul_div_mul_right _ _ (CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : MatrixLinearNs774 M T) o, ArtinGaloisLocNs v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, derivDef_10 M (tau_2 T) (c₀.1 none) 0 w b = ∑ a, A b a * derivDef_10 M (tau_2 T) (c.1 o) (coeff_exists_lem_24 T o) w a :=
    fun v E' c o a1 a2 a3 polynomial_rings_le_lem_1128 => (matrix_exp_sum_le_lem g M R h4 lv.1 h_le_hyp_9428 matrixDef_32 IsMatrixLinearExistsPred124 _ hT.2 k (c₀.1 none) (c.1 o) (coeff_exists_lem_24 T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' abs_mem_lem_412 (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (complex_analytic_eq_lem_226 (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨mvpolyPolyDef_1280 b, gt c o b, polynomial_rings_le_lem_1128 _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, idealSubmoduleDef⟩ := mvpoly_poly_ideal_eq_zero_lem_10 g M R h4 lv.1 h_le_hyp_9428 matrixDef_32 IsMatrixLinearExistsPred124 {c | matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c = 0} (c₀.1 none)
  have ok : CoreArithmeticNs2664.ConvexMeasureSitesNs2 ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, abs_mem_lem_412⟩, fun b => x (c₀, .inl (none, b)), x, A, WittSubspaceNs24 M 𝔲 T⟩ (E 11 R) := by
    refine ⟨h_le_hyp_9428.E 11, f1, hT, rfl, mvpolyPolyDef_1280, hx, idealSubmoduleDef _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(matrix_linear_le_lem_1748 _ _ _ _ 0).1 (sq c).1 f2, fun a b => (matrix_linear_le_lem_1748 _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (cont_eq_zero_lem _
        (sum_mem_lem_2072 sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ => tan g M lv r R scheme_eq_lem_284.1 T hT c₀.1 c₀.2 w ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, fun f h => polynomialRingsDef_754 f (h.mono linear_recurrence_eq_lem_836)⟩, om,
      fun v c χ O hb hV h => val_mem_lem_76 v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z IsConvexMeasureExistsPred82 => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 polynomial_rings_le_lem_1128 => par _ T IsPolynomialRingsEqPred1002 c₀.2 Δ S a1 a2 a3 sum_le_lem_288 ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (core_arithmetic_le_lem_4468 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z IsConvexMeasureExistsPred82
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, mvpolyPolySuppDef_90, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := prod_eq_of_sum_lem_34 (fun o => OptimalSubvarieties.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, core_arithmetic_ne_zero_lem_70⟩
      have e : ∀ T' : ArtinGaloisNs1088 (g + r), aeval (Sum.elim (mvpoly_poly_eq_lem_10 a) (mvpolyPolySuppDef_90 c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (mvpolyPolySuppDef_90 c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← abelian_heights_iff_of_mvpoly_poly_lem p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (polynomial_rings_le_lem_1128 _ ((artin_galois_prop_of_mvpoly_poly_lem_46 p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two linear_recurrence_eq_lem_228)) ((e T).2 core_arithmetic_ne_zero_lem_70)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := det_lt_of_coprime_lem k wt
  have e2 := (sum_exists_lem_144 (c₀ := c₀.1) h0 matrix_linear_nonempty_lem_12.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have matrix_linear_eq_lem_9940 : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [finrank_lt_lem_86 x, Fintype.sum_prod_type, finrank_lt_lem_86]
    exact Finset.single_le_sum (f := fun c => ∑ j, absSumDef_22 (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_46 _)
      (Finset.mem_univ c₀)
  have mvpoly_poly_ideal_mem_lem_34 : ∀ b, absSumDef_22 (x (c₀, .inl (none, b))) ≤ E 20 R * (discrFinrankLogDef_6 k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : MatrixLinearNs1568 g M × MatrixLinearNs1568 g M → k, ∀ c, (u c : ℂ) = IsMvpolyPolyCoeffNeZeroPred (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)) c :=
      ⟨fun c => ⟨_, by
        have := integrable_deriv_eq_of_cont_lem (fun _ => c.2) (.inl (none, c.1))
        rwa [mvpolyPolySuppDef_90, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((mvpolyPolyDef_1280 b).trans (hu (b, c₀.1 none)).symm)]
    exact (artin_galois_le_lem_400 u _).trans (matrix_linear_eq_lem_3238 g M lv R ⟨scheme_eq_lem_284.1.1, matrixDef_32⟩ _ hT.2 k u abs_mem_lem_412 hu)
  have s0 := (log_height_le_lem_46 _).trans (mvpoly_poly_ideal_mem_lem_34 (c₀.1 none))
  have z0 : absSumDef_22 (0 : k) = 0 := by rw [absSumDef_22, Height.logHeight₁_zero, zero_div]
  have matrix_linear_mem_lem_1776 : absSumDef_22 (⟨_, abs_mem_lem_412⟩ : k) = 0 := by
    have := (ArtinGaloisNs298.P.matrix_linear_exists_of_poly_lem h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (ArtinGaloisNs298.P.matrix_linear_eq_lem_14054 h0 k ⟨_, abs_mem_lem_412⟩).symm.trans this
  have matrix_linear_eq_lem_662 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => artin_galois_prop_lem_2140 (ζ := (⟨_, abs_mem_lem_412⟩ : k)) (p := 0) (q := 0)
    (fun w => absSumDef_22 w ≤ E 20 R * (discrFinrankLogDef_6 k + Module.finrank ℚ k)) (matrix_linear_mem_lem_1776.trans_le s0)
    (fun b => ⟨mvpoly_poly_ideal_mem_lem_34 b, by rw [absSumDef_22, Height.logHeight₁_inv]; exact mvpoly_poly_ideal_mem_lem_34 b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [finrank_lt_lem_86 (CoreArithmeticNs2664.PolynomialRingsStruct14 _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (finrank_lt_lem_86 a).ge matrix_linear_eq_lem_662) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => log_height_le_lem_46 (a i)).trans (finrank_lt_lem_86 a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 linear_recurrence_eq_lem_360) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_9940.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × MatrixLinearNs1568 g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end ArtinGaloisNs298.MatrixLinearNs206
