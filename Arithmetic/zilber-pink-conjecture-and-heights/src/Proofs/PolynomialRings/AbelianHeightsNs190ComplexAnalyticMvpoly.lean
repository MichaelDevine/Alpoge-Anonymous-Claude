import Proofs.AbelianHeights.PolynomialRingsNs856AbelianHeights462
import Proofs.AbelianHeights.AbelianHeightsNs208MatrixLinear1608
import Proofs.ComplexAnalytic.AComplexAnalyticEventually
import Proofs.ComplexAnalytic.ASubmoduleMem284
import Proofs.PolynomialRings.AAbsExistsMvpoly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.AbelianHeightsNs190
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)
open PolynomialRingsNs856 (AbelianHeightsNs16 CoreArithmeticNs428 derivCoeffNatDegDef)
attribute [local irreducible] A

theorem complex_analytic_prop_of_mvpoly_poly_lem_14 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (s1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1854) (sec : IsMatrixEventuallyPred2) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyIdealStruct98) (ib : MvpolyPolyIdealStruct8) (convexMeasureDef_662 : IsAbelianHeightsEqPred150) :
    IsAbelianHeightsEqPred326 := by
  intro matrixMatrixDef_250 hn eq sp combinatoricsGraphDef_88 core_arithmetic_eq_lem_10620 matrixLinearDef_184 artin_galois_le_lem_820 s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, matrixLinearDef_936, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := PolynomialRingsNs856.abelian_heights_prop_lem_462 η I pre.1
  have zmodDef_400 := (polynomial_rings_le_lem_132 pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := abelian_heights_le_lem_14 b le zmodDef_400 hE ht
  have B : ∀ j, ContainsSpecialLinear (A j R) := fun j => polynomial_rings_le_lem_736 b (matrix_linear_le_lem_576 j R)
  have matrix_linear_eq_lem_2192 : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (mono_eq_lem_66 i j R).trans_le (core_arithmetic_le_lem_4240 h R)
  obtain ⟨artinGaloisDef_1328, fr⟩ := artin_galois_le_lem_820 ℂ κ s (A 1 R) δ η I (B 1) (n.trans (matrix_linear_le_lem_576 1 R)) S (pre.mono (matrix_linear_le_lem_576 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = CoreArithmeticNs428 δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← core_arithmetic_eq_lem_4466] at artinGaloisDef_1328 fr
  have : Fintype L := (hL ▸ S.core_arithmetic_le_lem_5908 _).fintype
  replace artinGaloisDef_1328 : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans artinGaloisDef_1328).trans (core_arithmetic_le_lem_4240 l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (PolynomialRingsNs856.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using fun q : L => fr q q.2
  have contDef_4 : CoreArithmeticNs228 (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (matrix_linear_le_lem_576 _ _)) (pre.mono (matrix_linear_le_lem_576 _ _)) q
    (matrix_linear_le_lem_814 (K.poly_nat_deg_eq_lem_22 (B 2) (n.trans (matrix_linear_le_lem_576 _ _)) (supp_coeff_iff_of_mvpoly_poly_lem_6 (f1 q)) (supp_coeff_iff_of_mvpoly_poly_lem_6 (f2 q)) ((mvpoly_poly_coeff_mem_lem _ _).trans_ne (linear_recurrence_eq_lem_228 q))
      (by rw [mvpoly_poly_coeff_mem_lem, mvpoly_poly_coeff_mem_lem]; exact linear_recurrence_eq_lem_836 q)) (matrix_linear_eq_lem_2192 1 2 3 le_rfl))).mono (matrix_linear_eq_lem_2192 _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, IsDiffOnDiffNormMemPred⟩ := PolynomialRingsNs856.diff_prop_of_deriv_lem_2 (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) contDef_4.matrix_linear_eq_of_mvpoly_poly_lem rfl matrixLinearDef_936 H H0
  rw [← hE] at IsDiffOnDiffNormMemPred
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, matrix_linear_eq_lem_4104, matrixLinearDef_1292, hz⟩ := PolynomialRingsNs856.abelian_heights_prop_of_mvpoly_poly_lem_10 (RingHom.id ℂ) p1 mvpoly_poly_tot_deg_exists_lem_18 ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz IsDiffOnDiffNormMemPred
  have pr := (p1 L AlgebraicNumbers ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have h_dvd_hyp_108 := core_arithmetic_le_lem_4240 (show 1 ≤ 8 by omega) R
  have val_fld_3346 := core_arithmetic_le_lem_4240 (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, mvpoly_poly_eq_lem_1986, e1⟩ := combinatoricsGraphDef_88 s L ξ _ _ (B 8) (artinGaloisDef_1328 8 (by omega)) contDef_4 a₀ b₀ (|C| ^ t) matrix_linear_eq_lem_4104 fun y hy u => (matrixLinearDef_1292 y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, core_arithmetic_ne_zero_lem_70, polynomial_rings_not_lem_24, hQ⟩ := core_arithmetic_eq_lem_10620 s L ξ _ _ (B 10) (artinGaloisDef_1328 10 (by omega)) (contDef_4.mono val_fld_3346) {u // ∃ Q, PolynomialRingsNs1006 ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((mvpolyPolySuppDef_10 (B 9) (artinGaloisDef_1328 9 (by omega))).trans (matrix_linear_eq_lem_2192 1 9 10 le_rfl)) (d1.trans (matrix_linear_eq_lem_2192 _ 8 10 (by omega)))
    (d2.trans (matrix_linear_eq_lem_2192 _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 mvpoly_poly_eq_lem_1986) mvpoly_poly_eq_lem_1986) fun u => ⟨mvpoly_poly_le_of_deg_lem (B 10) s1 _ _ _ (by omega), u.2⟩
  have prop_fld_1110 := matrix_linear_eq_lem_2192 40 10 60 (by omega)
  replace p2 := mvpoly_poly_inj_le_lem p2 prop_fld_1110
  replace core_arithmetic_ne_zero_lem_70 := mvpoly_poly_inj_le_lem core_arithmetic_ne_zero_lem_70 prop_fld_1110
  have matrix_linear_iff_lem_120 : ∀ {P : MvPolynomial L ℂ}, PolynomialRingsNs8 (A 60 R) P → eval ξ P = 0 → P ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers ξ := fun p u =>
    Ideal.subset_span ⟨fun m => polynomial_rings_mem_lem_318 (p.2 m), u⟩
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using contDef_4.2
  have matrix_linear_ne_zero_lem_490 : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => artin_galois_iff_lem_816.1 (polynomial_rings_le_lem_1634 ind (matrix_linear_eq_lem_2192 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (matrix_linear_le_lem_576 2 R)).ext eq (B 2) (n.trans (matrix_linear_le_lem_576 _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨supp_coeff_iff_of_mvpoly_poly_lem_6 (f2 q), (mvpoly_poly_coeff_mem_lem _ _).trans_ne (linear_recurrence_eq_lem_228 q)⟩) sp (artinGaloisDef_1328 2 le_rfl) id rfl hy (matrix_linear_ne_zero_lem_490 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have h_eq_hyp_7494 := (card_prod_ne_zero_lem (B 59)).trans (matrix_linear_eq_lem_2192 1 59 60 le_rfl)
  have h_eq_hyp_4472 := (card_prod_ne_zero_lem (B 65)).trans (matrix_linear_eq_lem_2192 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, artin_galois_eq_lem_1126⟩ := (contDef_4.mono (core_arithmetic_le_lem_4240 (show 8 ≤ 60 by omega) R)).ext eq (B 60) (artinGaloisDef_1328 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => polynomial_rings_not_lem_24 (Ideal.mul_mem_right _ _ (matrix_linear_iff_lem_120 p2 u))⟩ (Option.rec ⟨core_arithmetic_ne_zero_lem_70, fun u => polynomial_rings_not_lem_24 (Ideal.mul_mem_left _ _ (matrix_linear_iff_lem_120 core_arithmetic_ne_zero_lem_70 u))⟩
      fun q => ⟨mvpoly_poly_inj_le_lem (deriv_prod_le_lem (B 8) s1 witt_subspace_eq_lem_2272 (witt_subspace_eq_lem_336 q) _ _) (matrix_linear_eq_lem_2192 1 8 60 (by omega)), ((mvpoly_poly_coeff_mem_lem _ _).trans (polynomial_rings_eq_of_mvpoly_poly_lem_1084 ξ q _)).trans_ne (matrix_linear_ne_zero_lem_334 q)⟩)) sp
    (by have := artinGaloisDef_1328 59 (by omega); have := K.P.IsCoreArithmeticEqPred2 (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (matrix_linear_ne_zero_lem_490 60 (by omega))
  have artinGaloisDef_1474 : ∀ q, x q ∈ k := fun q => by
    have := mvpoly_poly_eq_zero_lem_34 hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (linear_recurrence_eq_lem_836 q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((mvpoly_poly_coeff_mem_lem _ _).symm.trans_ne (u1 q)) this, ← abs_mem_lem_412, ← abs_mem_lem_412]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, artinGaloisDef_1474 q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) artinGaloisDef_1474) (eval_mem (fun i _ => hk _ (core_arithmetic_ne_zero_lem_70.2 i)) artinGaloisDef_1474)⟩, rfl⟩
  refine (top h0 (convexMeasureDef_662 matrixMatrixDef_250 hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨polynomial_rings_le_of_mvpoly_poly_lem_100 (witt_subspace_eq_lem_336 q) (core_arithmetic_le_lem_4240 (show 8 ≤ 66 by omega) R), core_arithmetic_exists_lem_182 q, fun c => artin_galois_eq_lem_1126 (some (some q))
      ((mvpoly_poly_coeff_mem_lem _ _).trans ((abs_mem_lem_412 Y _).symm.trans (congrArg Subtype.val ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (artin_galois_eq_lem_1126 none) (artin_galois_eq_lem_1126 (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := artinGaloisDef_1328 65 (by omega); have := matrix_linear_eq_lem_2192 1 60 65 (by omega); have := matrix_linear_le_lem_576 65 R; have := core_arithmetic_le_lem_4240 (show 1 ≤ 65 by omega) R; omega)
    (polynomial_rings_le_lem_1634 ind (matrix_linear_eq_lem_2192 4 66 70 le_rfl)) fun v τ t0 core_arithmetic_eq_lem_15176 x' x₁ c p q o hp hq => ?_).trans_eq (by rw [mono_eq_lem_66])
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => mvpoly_poly_eq_lem_4 pr matrix_linear_eq_lem_4104 (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := abelianHeightsDef_260.2 _ hx (show eval _ b₂ ≠ 0 from artin_galois_eq_lem_1126 (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine matrixLinearDef_184 k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (artinGaloisDef_1328 60 (by omega))) hk abelianHeightsDef_260.1 (complexAnalyticDef_38.trans prop_fld_1110)
    (fun i => mvpoly_poly_inj_le_lem (complexAnalyticDef_128 i) prop_fld_1110) t0 core_arithmetic_eq_lem_15176 (fun q => q.2) ?_
  push_cast
  exact this
theorem polynomial_rings_eq_lem_5122 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) (p1 : MatrixLinearNs2372.F.PolynomialRingsNs244) (s1 : MatrixLinearNs2372.CurveReduction.PolynomialRingsNs244) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.CurveReduction.MatrixLinearNs1854) : IsAbelianHeightsEqPred326 :=
  complex_analytic_prop_of_mvpoly_poly_lem_14 h0 p1 s1 witt_subspace_eq_lem_2272 PureShimura.Z.A.coeffSumDef_2 PureShimura.Z.A.complex_analytic_eq_lem_852 PureShimura.Z.A.core_arithmetic_eq_lem_21776 AbelianHeightsNs208.cont_mem_lem_26
end PureShimuraBounds.Z.AbelianHeightsNs190
