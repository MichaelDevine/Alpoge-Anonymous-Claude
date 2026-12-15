import Proofs.PolynomialRings.EComplexAnalyticEq
import Proofs.ComplexAnalytic.RComplexAnalyticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
open MatrixLinearNs2372.ComplexAnalyticNs108.R (polynomial_rings_eq_of_lin_indep_lem complex_analytic_mem_lem_82 tendsto_exists_lem_18 tendsto_eq_lem_426 convexMeasureDef_898 core_arithmetic_eventually_lem_48)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CoreArithmeticNs30 C m} {g : CoreArithmeticNs1034} {R : CoreArithmeticInjNs2 D g}

theorem norm_prod_le_lem_20 {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : IsPolynomialRingsEqPred490 D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ normSumProdDef D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (MatrixLinearNs1090 g n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hX : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (h : CoreArithmeticNs1474 I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → TensorLiouvilleUltraNs g (Fin m)} (B : MatrixLinearNs118 S r y β)
include h B

theorem polynomial_rings_eq_lem_4528 (i : Fin m) : IsMvpolyPolyAnalyticExistsPred4 r y fun u => (β u).2 i := polynomial_rings_eq_of_lin_indep_lem.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.matrix_linear_nonempty_lem_12 _ (B.2 u hu)
    rw [show convex_measure_eq_lem_4730 r y u = _ from a, show (β u).2 i = _ from b i]
    exact MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_256.2 fun O k k' => MatrixLinearNs2372.CurveReduction.artin_galois_mem_lem_256.1 (complex_analytic_mem_lem_82 φ (h.bas.2 i)) O
      (fun c => by simpa only [mvpoly_poly_le_lem_312] using k (finSuccEquiv n c)) k'⟩
include hX
theorem polynomial_rings_eq_lem_336 (Λ : CoreArithmeticNs428 C ζ m₀ l Y') (j : Bool) (a : Λ.A) : IsMvpolyPolyAnalyticExistsPred4 r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Λ.small I.c₀
  have k := fun u hu => (h.matrix_linear_nonempty_lem_12 _ (B.2 u hu)).1.2 j
  exact polynomial_rings_eq_of_lin_indep_lem.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (polynomial_rings_eq_lem_4038 hX R (polynomial_rings_mem_lem_94 h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => MatrixLinearNs2372.CurveReduction.artin_galois_mem_of_poly_coeff_lem_12 (witt_subspace_eq_lem_336.1.map (mvpolyPolyDef_146 _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact MatrixLinearNs2372.CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 _ (fun c => (k u hu).2.2 c ▸ (polynomial_rings_eq_of_lin_indep_lem.1 (polynomial_rings_eq_lem_4528 h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (core_arithmetic_exists_lem_182 _ (k u hu).1 (k u hu).2.1 a))⟩
theorem tendsto_eq_lem_434 {j : Bool} {b : IsPolynomialRingsEqPred490 D.n ℝ} (hb : MatrixLinearNs2860 D (fun u => R.pt j (β u).1) b) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun _ u =>
    ((h.matrix_linear_nonempty_lem_12 _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem convexMeasureDef_2 (artin_galois_le_lem_818 : IsExpNormAbsExistsPred2) (pu : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct390) : CombinatoricsGraphNs804 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β convex_measure_exists_lem_240 M ⟨⟨T₀, hT, A, _, PolynomialRingsNs498, h1⟩, h2, h3⟩ h P i =>
    ⟨polynomial_rings_eq_lem_4528 h (P.matrix_linear_le_of_matrix_lem_2 i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => tendsto_exists_lem_18 pu (polynomial_rings_eq_lem_4528 h (P.matrix_linear_le_of_matrix_lem_2 i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_eq_lem_426 hz hs)
  have pt := (convexMeasureDef_898.eventually core_arithmetic_eventually_lem_48).mono fun x u => h.matrix_linear_nonempty_lem_12 _ ((P.matrix_linear_le_of_matrix_lem_2 i).2 _ u)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [MatrixLinearNs2372.CurveReduction.mvpoly_poly_mem_lem_304 φ h.bas.2, MatrixLinearNs2372.CurveReduction.mvpoly_poly_mem_lem_304 φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, MatrixLinearNs2860 D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_eq_lem_434 hX h (P.matrix_linear_le_of_matrix_lem_2 i) hb ((IsIdealAbsExistsPred C).artin_galois_prop_lem_1672 c)) ((ha _).mul (tendsto_eq_lem_434 hX h (P.matrix_linear_le_of_matrix_lem_2 i) hb ((IsIdealAbsExistsPred C).artin_galois_prop_lem_1672 _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (IsIdealAbsExistsPred C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := artin_galois_le_lem_818 D C
    have : ∀ j, ∃ b, MatrixLinearNs2860 D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.mvpoly_poly_eq_lem_1530 i j (by
      have e := mvpoly_poly_tot_deg_exists_lem_18 (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [PolynomialRingsNs498 t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (norm_prod_le_lem_20 hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := matrix_linear_eq_lem_7162 (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (mvpoly_poly_tot_deg_exists_lem_18 (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (IsIdealAbsExistsPred C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 b hb.1
  obtain ⟨c, a3, polynomial_rings_le_lem_1128⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using mvpoly_poly_tot_deg_exists_lem_18 (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans polynomial_rings_le_lem_1128)

end PureShimura.H.E
