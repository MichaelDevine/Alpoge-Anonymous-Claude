import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticMvpoly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_rings_eq_lem_4056 : IsMatrixLinearEqPred850 := by
  intro sqrtNormIntegralDef complex_analytic_eq_lem_634 core_arithmetic_iff_lem_756 h_step_hyp_42168 h_step_hyp_43216 h_step_hyp_21946 h_step_hyp_18844 mvpoly_poly_ideal_eq_zero_lem_10 good coreArithmeticDef_2492 _ germ tan least atlas fin matrix_eq_lem_630 h_step_hyp_15002 h_step_hyp_824 polynomial_rings_eq_lem_5770 schemes_curves_eq_lem_1218 complex_analytic_eq_lem_526 h_step_hyp_14704 mvpoly_poly_deriv_eq_lem_82 g
  classical
  obtain ⟨M₀, prop_fld_1538, h_step_hyp_24042⟩ := atlas g
  obtain ⟨M₁, hM1, h_le_hyp_10802⟩ := good g
  refine ⟨M₀ * M₁, Nat.mul_pos prop_fld_1538 hM1, fun M hM hd r => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_le_hyp_10802 M hM ((dvd_mul_left _ _).trans hd)
  have hB := coreArithmeticDef_2492 g r M c 𝒯 hG
  choose L _ _ 𝒞 hfin hcov using h_step_hyp_24042 M hM ((dvd_mul_right _ _).trans hd) r
  suffices key : ∀ c₀ (X : ComplexAnalyticNs30 g r M (L c₀) c₀), ∃ 𝒥 : MatrixLinearNs166 g r M, 𝒥.MatrixLinearNs1428 ∧ 𝒥.Ω = sym '' X.U.Ω by
    choose 𝒥 h1 h2 using key
    refine ⟨⋃ c₀, 𝒥 c₀ '' 𝒞 c₀, Set.finite_iUnion fun c₀ => (hfin c₀).image _, ?_, fun T hT => ?_⟩
    · rintro _ ⟨_, ⟨c₀, rfl⟩, X, -, rfl⟩
      exact h1 _ _
    · obtain ⟨k, hk⟩ := (hB.off T hT).2 none
      obtain ⟨X, hX, core_arithmetic_eq_lem_15176⟩ := hcov (none, k) (mvpolyPolySuppDef_10 T) (by show sym _ ∈ absDef_574 g r; rwa [matrix_eq_lem_2478 hT.1])
        (by rwa [matrix_eq_lem_2478 hT.1])
      exact ⟨_, Set.mem_iUnion.2 ⟨_, X, hX, rfl⟩, h2 _ _ ▸ ⟨_, core_arithmetic_eq_lem_15176, matrix_eq_lem_2478 hT.1⟩⟩
  intro c₀ X
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  obtain ⟨𝒢, h𝒢⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance X.P
  choose R hR h_step_hyp_14068 using X.C.abs_eq_lem_1334
  choose β hβ using X.full.mvpolyPolySuppDef_10
  obtain ⟨k₀, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694, prop_fld_1940⟩ := schemes_curves_eq_lem_3818
    ((⋃ P ∈ 𝒢, Set.range fun m => P.coeff m) ∪ Set.range fun x : Fin X.n × ℕ × _ => ((R x.1).coeff x.2.1).coeff x.2.2)
    ((𝒢.countable_toSet.biUnion fun _ _ => Set.countable_range _).union (Set.countable_range _))
  have ho : ∀ P ∈ 𝒢, Over k₀ P := fun P hP m => prop_fld_1940 (Or.inl (Set.mem_biUnion hP ⟨m, rfl⟩))
  let e := Fintype.equivFin (Fin X.n ⊕ (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) ⊕ Unit)
  let Φ : complexAnalyticDef_90 (g + r) → Fin X.n ⊕ (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) ⊕ Unit → ℂ := fun v =>
    Sum.elim (X.U.x v) (Sum.elim (fun q => X.C.IsPrimeAbsMemPred v q.1 q.2) fun _ => (X.C.IsPrimeAbsMemPred v).det⁻¹)
  have hΦ : ∀ v ∈ X.U.Ω, ∀ q, AnalyticAt ℂ (fun u => Φ u q) v := by
    rintro v core_arithmetic_eq_lem_15176 (j | q | _)
    exacts [analyticAt_pi_iff.1 (X.U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) j, X.C.val_fld_4678 _ _ v core_arithmetic_eq_lem_15176,
      (det_eq_of_matrix_lem_122 fun i j => X.C.val_fld_4678 i j v core_arithmetic_eq_lem_15176).inv (X.C.ne _ (hW v core_arithmetic_eq_lem_15176)).2]
  let 𝒥 : MatrixLinearNs166 g r M := ⟨_, c₀, sym '' X.U.Ω, fun T => Φ (mvpolyPolySuppDef_10 T) ∘ e.symm, k₀, ⟨schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩, by
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have hc : AnalyticAt ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => mvpolyPolySuppDef_10 (of T)) (sym v) :=
      analyticAt_pi_iff.2 fun p => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p.1.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin (g + r) → ℂ) p.1.1)).analyticAt _
    refine ⟨X.mu.mem v core_arithmetic_eq_lem_15176, (X.rat v core_arithmetic_eq_lem_15176).1, ?_, fun T => Φ (mvpolyPolySuppDef_10 (of T)) ∘ e.symm, analyticAt_pi_iff.2 fun q =>
      AnalyticAt.comp_of_eq (g := fun u => Φ u (e.symm q)) (hΦ v core_arithmetic_eq_lem_15176 _) hc (core_arithmetic_eq_lem_766 v), Eventually.of_forall fun _ => rfl⟩
    have h1 : ∀ᶠ T : ArtinGaloisNs1088 (g + r) in 𝓝 (sym v), mvpolyPolySuppDef_10 T ∈ X.U.Ω :=
      hc.continuousAt.eventually (X.U.isOpen.mem_nhds (by show mvpolyPolySuppDef_10 (sym v) ∈ _; rwa [core_arithmetic_eq_lem_766]))
    exact eventually_nhdsWithin_iff.2 (h1.mono fun T h hT => ⟨_, h, matrix_eq_lem_2478 hT.1⟩)⟩
  refine ⟨𝒥, fun z ξ D K hK hk hz hrel hind => ?_, rfl⟩
  let ν : Fin X.n ⊕ (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) ⊕ Unit → EuclideanPlaneR2 (g + r) ⊕ tensorLiouvilleDef_74 g r M ⊕ Fin 𝒥.n := fun q => .inr (.inr (e q))
  have hη : ∀ v q, 𝒥.η (sym v) (ν q) = Φ v q := fun v q => by
    show Φ (mvpolyPolySuppDef_10 (sym v)) (e.symm (e q)) = _
    rw [core_arithmetic_eq_lem_766, e.symm_apply_apply]
  have hdir : ∀ v ∈ X.U.Ω, ∀ Δ q, derivDef_6 𝒥.η (sym v) Δ (ν q) = fderiv ℂ (fun u => Φ u q) v (mvpolyPolySuppDef_10 Δ) := fun v core_arithmetic_eq_lem_15176 Δ q => by
    rw [← artin_galois_eq_lem_1002 (hΦ v core_arithmetic_eq_lem_15176 q).differentiableAt]
    show deriv (fun t : ℂ => Φ (mvpolyPolySuppDef_10 (sym v + t • Δ)) (e.symm (e q))) 0 = _
    rw [e.symm_apply_apply]
  have rel : ∀ P₁ P₂ : MvPolynomial (_ ⊕ _) ℤ, (∀ v ∈ X.U.Ω, ∀ Δ,
      MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (derivDef_6 𝒥.η (sym v) Δ)) P₁ =
        MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (derivDef_6 𝒥.η (sym v) Δ)) P₂) → ∀ j,
      MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₁ = MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₂ :=
    fun P₁ P₂ h j => by
      have := hrel (MvPolynomial.map (algebraMap ℤ ℂ) (P₁ - P₂))
        (fun m => by rw [MvPolynomial.coeff_map]; exact intCast_mem _ _) (by
          rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ Δ -
          rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, h v core_arithmetic_eq_lem_15176 Δ, sub_self]) j
      rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, sub_eq_zero] at this
  obtain ⟨v, core_arithmetic_eq_lem_15176, hxv⟩ : (fun j => ξ (ν (.inl j))) ∈ X.U.x '' X.U.Ω := by
    rw [← X.complex_analytic_exists_of_deriv_inj_lem.2, ← h𝒢, MvPolynomial.zeroLocus_span]
    intro P hP
    have := hrel (MvPolynomial.rename (fun j => Sum.inl (ν (.inl j))) P) (polynomial_rings_prop_of_mvpoly_poly_lem_910 (ho P hP) fun i j h => by
      simpa [ν] using h) (by
        rintro _ ⟨u, hu, rfl⟩ Δ -
        rw [MvPolynomial.eval_rename]
        have h1 : X.U.x u ∈ MvPolynomial.zeroLocus ℂ X.P := X.complex_analytic_exists_of_deriv_inj_lem.2 ▸ ⟨u, hu, rfl⟩
        have h2 := h1 P (h𝒢 ▸ Ideal.subset_span hP)
        rw [show X.U.x u = fun j => 𝒥.η (sym u) (ν (.inl j)) from funext fun j => (hη u (.inl j)).symm] at h2
        exact h2) ⟨0, hz⟩
    rw [MvPolynomial.eval_rename] at this
    exact this
  have hx : ∀ j, ξ (ν (.inl j)) = X.U.x v j := fun j => (congrFun hxv j).symm
  have r2 : ∀ k, ξ (.inr (.inl k)) = X.U.x v (X.ι k) := fun k => by
    have := rel (MvPolynomial.X (.inl (.inr (.inl k)))) (MvPolynomial.X (.inl (ν (.inl (X.ι k))))) (fun u hu Δ => by
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, hη]
      exact ((X.rat u hu).2 k).symm) ⟨0, hz⟩
    simpa only [MvPolynomial.aeval_X, Sum.elim_inl, hx] using this
  let y : AbelianHeightsNs14 (g + r) ℂ := of fun i j => ξ (ν (.inr (.inl (i, j))))
  have matrix_linear_le_lem_238 : y.det ≠ 0 := by
    have hd : ∀ F : _ ⊕ _ → ℂ, MvPolynomial.aeval F (of fun i j => (MvPolynomial.X (.inl (ν (.inr (.inl (i, j))))) :
        MvPolynomial (_ ⊕ (EuclideanPlaneR2 (g + r) ⊕ tensorLiouvilleDef_74 g r M ⊕ Fin 𝒥.n)) ℤ)).det =
        (of fun i j => F (.inl (ν (.inr (.inl (i, j)))))).det := fun F => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp
    have := rel ((of fun i j => MvPolynomial.X (.inl (ν (.inr (.inl (i, j)))))).det *
      MvPolynomial.X (.inl (ν (.inr (.inr ()))))) 1 (fun u hu Δ => by
        simp only [map_mul, map_one, hd, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        exact mul_inv_cancel₀ (X.C.ne _ (hW u hu)).2) ⟨0, hz⟩
    simp only [map_mul, map_one, hd, Sum.elim_inl] at this
    exact left_ne_zero_of_mul_eq_one this
  have matrix_linear_le_lem_1950 : y.toBlocks₁₂ = sym (fun p => ξ (.inl p.1)) * y.toBlocks₂₂ := by
    ext i j
    have := rel (MvPolynomial.X (.inl (ν (.inr (.inl (.inl i, .inr j))))))
      (∑ k, MvPolynomial.X (.inl (.inl (IsArtinGaloisLtPred2 i k).1)) * MvPolynomial.X (.inl (ν (.inr (.inl (.inr k, .inr j))))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        refine (congrFun (congrFun (X.C.flag u hu) i) j).trans
          (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
        rw [matrix_linear_lt_lem_346, ← congrFun (core_arithmetic_eq_lem_766 u) (IsArtinGaloisLtPred2 i k)]
        rfl) ⟨0, hz⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at this
    simp only [Matrix.mul_apply, matrix_linear_lt_lem_346]
    exact this
  have val_fld_864 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v := fun j => by
    ext a b
    have := rel (MvPolynomial.X (.inr (ν (.inr (.inl (a, b))))))
      (∑ l, MvPolynomial.X (.inl (ν (.inr (.inl (a, l))))) *
        ∑ k, MvPolynomial.X (.inr (ν (.inl (X.C.f k)))) * MvPolynomial.X (.inl (ν (.inl (β k l b)))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hη, hdir u hu]
        have h1 := congrFun (congrFun (X.C.conn u (hW u hu) (mvpolyPolySuppDef_10 Δ)) a) b
        simp only [X.full.all.2, Pi.one_apply, inv_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, hβ _ _ _ u hu] at h1
        exact h1) j
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hx] at this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hβ _ _ _ v core_arithmetic_eq_lem_15176]
    exact this
  obtain ⟨K', hK', polynomial_rings_eq_lem_148, -⟩ := mvpoly_poly_ideal_eq_zero_lem_10.2 z D
  obtain rfl : K' = K := Subfield.ext fun t => (hK' t).trans (hK t).symm
  simp only [r2] at hind ⊢
  exact ⟨_, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, funext fun k => ((X.rat v core_arithmetic_eq_lem_15176).2 k).symm,
    complex_analytic_prop_of_mvpoly_poly_lem_2 sqrtNormIntegralDef complex_analytic_eq_lem_634 core_arithmetic_iff_lem_756 h_step_hyp_42168 h_step_hyp_43216 h_step_hyp_21946 h_step_hyp_18844 germ tan least fin matrix_eq_lem_630 h_step_hyp_15002 h_step_hyp_824 polynomial_rings_eq_lem_5770 schemes_curves_eq_lem_1218 complex_analytic_eq_lem_526 h_step_hyp_14704 mvpoly_poly_deriv_eq_lem_82 X
      (fun γ hγ => ((hB.mem γ).1 hγ).1) polynomial_rings_eq_lem_148 𝒢.finite_toSet (fun P hP m => hk (ho P hP m)) h𝒢
      (fun j => ⟨R j, hR j, fun n m => hk (prop_fld_1940 (Or.inr ⟨(j, n, m), rfl⟩)), fun u hu => h_step_hyp_14068 j u (hW u hu)⟩) D hK
      (fun p => ξ (.inl p)) core_arithmetic_eq_lem_15176 matrix_linear_le_lem_238 matrix_linear_le_lem_1950 val_fld_864 hind⟩

end OptimalSubvarieties.MatrixLinearNs1428
