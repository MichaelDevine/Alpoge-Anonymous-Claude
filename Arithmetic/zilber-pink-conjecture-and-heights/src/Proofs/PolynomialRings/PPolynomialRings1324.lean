import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CombinatoricsGraph.SchemesCurvesNsCoeffNatDeg
import Proofs.ArtinGalois.PMatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 Matrix
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open CoreArithmeticNs3762 (ArtinGaloisNs3002 Eqv WittSubspaceNs24 matrixMatrixDef_106 coeff_deg_sum_mem_lem)
variable {Fs : ℕ → ℕ} {PolynomialRingsNs2078 : WittSubspaceNs1120}

theorem polynomial_rings_prop_lem_1324 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {C : D.LinearRecurrenceNs6} {M : ℕ} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} (h_step_hyp_19804 : One D 𝔱) (hM : 0 < M)
    (h3 : 3 ∣ M) (hIs : Is o 1 C M m) : m.IsDiffMatrixExistsPred6 ⊤ := by
  classical
  have hns : ∀ i, ∃ (N : ℕ) (b : (m.κ →₀ ℕ) → MvPolynomial m.κ AlgebraicNumbers), MvPolynomial.X i ^ N -
      ∑ c ∈ m.χ, b c * MvPolynomial.monomial c 1 ∈ RingHom.ker (MvPolynomial.aeval m.z : MvPolynomial m.κ AlgebraicNumbers →ₐ[AlgebraicNumbers] T.R) := by
    intro i
    refine mvpoly_poly_sum_exists_lem_30 _ m.χ (fun w hw h_step_hyp_18768 => ?_) i
    by_contra hw0
    obtain ⟨c, hc, h_step_hyp_22396⟩ := supp_exists_of_mvpoly_poly_lem_4 h_step_hyp_19804 hM h3 hIs w hw0 fun P hP => hw P hP
    have := h_step_hyp_18768 c hc
    rw [MvPolynomial.aeval_monomial, map_one, one_mul] at this
    exact (Finsupp.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (h_step_hyp_22396 i hi)) this
  choose N b hb using hns
  have h_iff_hyp_24 : ∀ i, ∀ c ∈ m.χ, MvPolynomial.aeval m.z (b i c) ∈ m.A ⊤ ⊤ := by
    intro i c hc
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun μ hμ => mul_mem ?_ (prod_mem fun j _ =>
      pow_mem (show m.z j ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inr ⟨j, rfl⟩)) _)
    refine (show _ ∈ m.A ⊤ ⊤ from Subring.subset_closure (Or.inl ?_))
    refine Subring.mem_map.2 ⟨(b i c).coeff μ, ?_, rfl⟩
    exact ⟨trivial, by simp⟩
  intro i
  refine ⟨N i, fun c => if hc : c ∈ m.χ then (⟨MvPolynomial.aeval m.z (b i c), h_iff_hyp_24 i c hc⟩ : m.A ⊤ ⊤) else 0, ?_⟩
  have h1 := hb i
  rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X, map_sum, sub_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun c hc => ?_
  dsimp only
  rw [dif_pos hc, map_mul, MvPolynomial.aeval_monomial, map_one, one_mul]
  rfl
theorem polynomial_rings_eq_lem_7014 (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 Fs) (mvpoly_poly_ideal_mem_lem_2 : PureShimuraBounds.M.IsMatrixLinearEventuallyPred32 Fs) : PureShimuraBounds.M.IsExpMonoSuppEventuallyPred (PureShimuraBounds.IsCombinatoricsGraphLePred60 Fs) PolynomialRingsNs2078 := fun _ _ _ _ _ T _ m submoduleAbsDef_18 matrixLinearDef_666 z =>
  PureShimuraBounds.M.combinatorics_graph_eq_of_abs_lem_6 ((mvpoly_poly_ideal_mem_lem_2 T m submoduleAbsDef_18 z.mvpoly_poly_eq_lem_12.1).2.2 (polynomial_rings_prop_lem_1324 matrixLinearDef_666.1 z.core_arithmetic_eq_lem_15082.1 z.core_arithmetic_eq_lem_15082.2.1 z.is)) (matrixLinearDef_1292.IsMatrixLinearLePred76 1)

theorem polynomial_rings_prop_lem_180 (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 Fs) (mvpolyPolyIdealDef_138 : IsSubmoduleAbsExistsPred60) (mkPlacedTensor : AbsStruct106) (ta : IsMatrixLinearExistsPred460) (sp : PureShimuraBounds.M.IsArtinGaloisExistsPred296 Fs) (it : PureShimuraBounds.M.IsMatrixLinearEqZeroPred14 Fs) (de : PureShimuraBounds.M.IsArtinGaloisExistsPred582 Fs PolynomialRingsNs2078)
    (matrix_linear_exists_of_surj_lem : PureShimuraBounds.M.IsMatrixLinearEqPred678 Fs PolynomialRingsNs2078) (mvpoly_poly_ideal_mem_lem_2 : PureShimuraBounds.M.IsMatrixLinearEventuallyPred32 Fs) (nb : PureShimuraBounds.M.ConvexMeasureNs918 Fs) : PureShimuraBounds.M.PolynomialRingsNs1868 (PureShimuraBounds.IsCombinatoricsGraphLePred60 Fs) PolynomialRingsNs2078 := by
  classical
  intro D 𝔱 ρ C M T o m submoduleAbsDef_18 matrixLinearDef_666 z
  have ch := matrixLinearDef_1292.complex_analytic_eq_lem_4 z.sd.1
  obtain ⟨M0, LinearRecurrenceNs110, is, -⟩ := z.core_arithmetic_eq_lem_15082
  have on := matrixLinearDef_666.1
  have m0 := z.mvpoly_poly_eq_lem_12.1
  obtain ⟨π, s, d, F, dl, -, sp⟩ := sp T m submoduleAbsDef_18 z.mvpoly_poly_eq_lem_12
  have d2 := matrixLinearDef_1292.mul (Fs submoduleAbsDef_18) (a := 2) (c := Fs submoduleAbsDef_18)
  obtain ⟨x, x1, xs, de⟩ := de D M T o m (Fs (Fs submoduleAbsDef_18)) z.sum_eq_lem_2258.up 𝔱 ρ matrixLinearDef_666.up
  have core_arithmetic_le_lem_5742 := xs.linear_recurrence_le_lem
  obtain ⟨v, v1, ta⟩ := ta D 𝔱 ρ C M T o m on M0 LinearRecurrenceNs110 is x x1
  have al : ∀ f, T.ev x f ∈ AlgebraicNumbers := fun f => mem_algebraicClosure_iff.2 (((m.artin_galois_mem_lem_254 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgebraicNumbers fun a => m.core_arithmetic_le_lem_2526 (S := AlgebraicNumbers.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ AlgebraicNumbers by rw [AlgHom.commutes]; exact c.2) core_arithmetic_le_lem_5742 a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ)
  obtain ⟨S, hS⟩ : ∃ S : Set T.X, S = {y | ∃ g, PureShimuraBounds.MatrixLinearNs1734 (Fs (Fs (Fs submoduleAbsDef_18))) (o.mat g) ∧ Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) ∧ g • x = y} := ⟨_, rfl⟩
  have PolynomialRingsNs1298 : ∀ y ∈ S, PureShimuraBounds.M.CombinatoricsGraphNs270 m (Fs (Fs (Fs (Fs (Fs submoduleAbsDef_18))))) y := fun y a => by
    obtain ⟨g, u, -, rfl⟩ := hS.le a
    exact ((mvpoly_poly_ideal_mem_lem_2 T m (Fs (Fs (Fs (Fs submoduleAbsDef_18)))) m0.up).1 m g m0.up ((matrix_linear_exists_of_surj_lem (Fs (Fs (Fs submoduleAbsDef_18))) T D D o 1 M m z.sum_eq_lem_2258.up).1 D 1 M m g _ z.sum_eq_lem_2258.up u
      (by rw [mul_one, one_mul]))).2.2.1 x xs.up
  have it' := it T m (Fs (Fs (Fs (Fs (Fs submoduleAbsDef_18))))) m0.up (d + 2) (by omega) S PolynomialRingsNs1298 fun f a k u =>
    de (d + 2) (by omega) f a k fun g b c => u _ (hS.ge ⟨g, b, c, rfl⟩)
  obtain ⟨K1, sp⟩ := sp (Fs (Fs (Fs (Fs (Fs submoduleAbsDef_18))))) (by omega)
  have e1 : ∀ g, PureShimuraBounds.MatrixLinearNs1734 (Fs (Fs (Fs submoduleAbsDef_18))) (o.mat g) → ArtinGaloisNs3002 D D (Fs (Fs (Fs (Fs submoduleAbsDef_18)))).factorial (o.mat g) := fun g a =>
    PureShimuraBounds.M.abs_exists_lem_270 matrixLinearDef_1292 (PureShimuraBounds.M.matrix_linear_le_lem_2262 z.sd) a ((o.inj.2 _).1 ⟨g, rfl⟩).choose_spec
  have e0 := (Fs (Fs (Fs (Fs submoduleAbsDef_18)))).factorial_pos
  have el := matrixLinearDef_1292.computable_abs_exists_lem (Fs (Fs (Fs (Fs submoduleAbsDef_18)))) (a := (Fs (Fs (Fs (Fs submoduleAbsDef_18)))))
  generalize (Fs (Fs (Fs (Fs submoduleAbsDef_18)))).factorial = e at e0 e1 el
  have e2 : ArtinGaloisNs3002 D D e (o.mat 1) := by
    have := artin_galois_eq_lem_2690 (matrix_linear_mem_lem_924 (one_mem (D.core_arithmetic_eq_of_matrix_lem_476 M))) e0
    rwa [one_mul, show matrixMatrixDef_106 (1 : matrixLinearDef_768 D.n).1 = o.mat 1 from (Matrix.map_one _ Int.cast_zero Int.cast_one).trans (map_one _).symm] at this
  have matrix_linear_eq_lem_9940 := matrixLinearDef_1292.pow (Fs (Fs (Fs (Fs (Fs submoduleAbsDef_18))))) (a := e) (c := 2)
  refine ⟨e ^ 2, x, by omega, pow_pos e0 2, x1, xs.up, fun p hp n V h => ?_⟩
  obtain ⟨tac_step_4, co⟩ := sp p hp (by omega) V h
  have cp := (mvpoly_poly_ideal_mem_lem_2 T m submoduleAbsDef_18 m0).2.2 (polynomial_rings_prop_lem_1324 on M0 LinearRecurrenceNs110 is) p hp (by omega) V h
  have core_arithmetic_le_lem_4728 := it' p hp (by omega) V h
  have core_arithmetic_le_lem_2850 := fun y a => (PolynomialRingsNs1298 y a).IsConvexMeasureExistsPred2 p hp (by omega) V h
  have pt := xs.IsConvexMeasureExistsPred2 p hp (by omega) V h
  have nb := nb D 𝔱 ρ M submoduleAbsDef_18 z.sd matrixLinearDef_666 z.convex_measure_le_lem_54 p hp (by omega) V h
  have G : ArtinGaloisNs636 m V p := ⟨hp, _, π, s, K1, tac_step_4⟩
  have h_eq_hyp_6010 := fun σ => (nb σ).1 T.G o.mat m.Γ (fun g => by simpa only [one_mul, mul_one] using is.core_arithmetic_eq_of_matrix_lem_476 g)
    fun γ a => (o.inj.2 _).2 ⟨1, matrix_linear_mem_lem_924 a⟩
  refine ⟨G, cp, pt, h_eq_hyp_6010, fun hK h κ _ r δ R tor => ?_⟩
  have mem : ∀ j g, ArtinGaloisNs3002 D D e (o.mat g) → Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) → g * δ j * g⁻¹ ∈ o.mat ⁻¹' ρ.H V p M (ρ.J (j.cast o.can.2)) :=
    fun j g a b => by
      rw [Set.mem_preimage, map_mul, map_mul]
      exact (nb _).2 h e _ _ _ (Nat.coprime_of_lt_prime e0.ne' (by omega) hp).symm a (by
        rw [← map_mul, mul_inv_cancel, map_one]) b (tor j)
  have m1 := fun j => mem j 1 e2 (by simp)
  simp only [one_mul, inv_one, mul_one] at m1
  choose t l l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 using fun j => ta (δ j) (tor j).2.1
  have lv : ∀ j i, V.valuation (l j (ρ.J i)) = if i = j.cast o.can.2 then V.valuation p else 1 := fun j i => by
    have := (tor j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
      rw [ρ.wt]; simp [eq_comm]) (l1 j _)
    split_ifs at this ⊢ <;> simpa using this
  have T1 := fun j => mkPlacedTensor T m m V p κ κ r r G G R R o.can.1 cp _ (h_eq_hyp_6010 _) _ (m1 j) (t j) x (by
      obtain ⟨i, z⟩ := val_exists_lem_138 pt
      have q := val_exists_lem_30 (t j) (δ j • x) i
      rw [core_arithmetic_le_lem_1308, ← inv_inv (δ j), ← artin_galois_eq_lem_146] at q
      rw [eq_div_of_mul_eq (right_ne_zero_of_mul (q ▸ (mvpoly_poly_tot_deg_iff_lem_10.1 z).1)) q.symm]
      exact div_mem (al _) (al _))
    (by simpa [lv] using congrArg V.valuation (sqrtNormIntegralDef j)) ⟨pt, (core_arithmetic_le_lem_1308 j).symm ▸ pt⟩
  choose Φ φ pf using fun j => (T1 j).1
  have fa : ConvexMeasureNs1988 p r x t δ Φ φ := ⟨pf, ⟨pt, fun j => ⟨core_arithmetic_le_lem_1308 j, fun i => core_arithmetic_le_lem_6338 i _ (tor j).2.1⟩⟩, v, fun j i => l j (ρ.J (i.cast o.can.2)), v1,
    fun j i => ⟨core_arithmetic_le_lem_2090 j _ (pf j).pb i, (lv j _).trans (if_congr (Fin.cast_inj _) rfl rfl)⟩⟩
  obtain ⟨F', -, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := co κ r R
  refine ⟨t, Φ, φ, fa, mvpolyPolyIdealDef_138 T m m V p κ κ r r G G R R o.can.1 cp x t δ Φ φ fa d F' S PolynomialRingsNs1186 (MatrixLinearNs1124 1) core_arithmetic_le_lem_4728 fun y a =>
    ⟨core_arithmetic_le_lem_2850 y a, fun i => hK _ ((PolynomialRingsNs1298 y a).coreArithmeticDef_352 (by omega) i) ((core_arithmetic_le_lem_2850 y a).1 i), fun j => ?_⟩⟩
  obtain ⟨g, matrixLinearDef_936, g1, rfl⟩ := hS.le a
  obtain ⟨γ, b, c⟩ := (T1 j).2 m.Γ le_rfl (by simp) (by simpa using hp.ne_one) _ (m1 j) _ (mem j _ (e1 g matrixLinearDef_936) g1)
  refine ⟨_, c, γ⁻¹, inv_mem b, ?_⟩
  simp [mul_smul, ← T.polynomialRingsDef_124, (T.polynomialRingsDef_124 _ _ _).trans (core_arithmetic_le_lem_1308 j)]
end PureShimura.SchemesCurvesNs.P
