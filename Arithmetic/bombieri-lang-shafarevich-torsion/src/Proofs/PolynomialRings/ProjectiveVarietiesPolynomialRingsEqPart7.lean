import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.ComplexAnalytic.ComplexAnalyticNs96IdealIff104
import Proofs.MatrixLinear.ComplexAnalyticNs96InjExistsMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs3214CoreArithmeticEqPart17
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties
open ComplexAnalyticNs96

theorem polynomial_rings_eq_lem_7134 : CoreArithmeticNs14 → IsAbsExistsPred228 → IsMvpolyPolyDerivNeZeroPred → IsMatrixLinearFrequentlyPred2 → IsMonoNeZeroPred → IsContNormEventuallyPred → CoreArithmeticNs12 := by
  intro _ polynomial_rings_eq_lem_2330 sl dp co matrix_linear_iff_lem_120 E _ _ p m A τ δ₀ δ y hb hr hδ σ J J' _ _ u u' θ ϑ ν G G' P B c S IsMvpolyPolyCardExistsPred10
  classical
  have gp := SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_16568
  have sh : ∀ U Φ, IsDiffOnDiffMemPred τ U Φ → AbelianHeightsNs8 U (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G) (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G')
      (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) ∧ ∀ w ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ),
      mvpoly_poly_tot_deg_ne_zero_lem ϑ (fun w => complexAnalyticDef_134 (Φ w : A →+* ℂ) G') (fun w => P.complexAnalyticDef_134 (Φ w : A →+* ℂ)) w v = polynomial_rings_eq_lem_5570 ϑ δ G' P (Φ w) v := fun U Φ h =>
    (deriv_sum_eq_of_analytic_lem co S h.1 h.2.1).imp_right fun e w m j v => e δ w j v v fun i x =>
      (sl ℂ E p _ A τ δ₀ δ y hb hr hδ U Φ h).1 w m x (v i)
  have ex : ∃ j, ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), polynomial_rings_eq_lem_5570 ϑ δ G' P φ v = 0 := ⟨σ.r * σ.n, fun φ v => by
    obtain ⟨B', c', WittSubspaceNs1172, h⟩ := polynomial_rings_eq_lem_2330 ℂ E p _ A τ δ₀ δ y hb hr hδ
    have ArtinGaloisNs1956 : 1 ≤ 1 + ‖fun i => φ (y i)‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨Φ, h1, h2, -⟩ := h φ _ ArtinGaloisNs1956 fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)
    have m := Metric.mem_ball_self (x := fun i => φ (τ i)) (ε := (B' * (1 + ‖fun i => φ (y i)‖) ^ c')⁻¹) (by positivity)
    have e := (sh _ Φ h1).2 _ m _ v
    rw [h2] at e
    exact e.symm.trans (S.iter.nil p _ _ _ _ (sh _ Φ h1).1 _ m v)⟩
  obtain ⟨j, last, nz⟩ : ∃ j, (∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin (j + 1) → Fin p → ℂ), polynomial_rings_eq_lem_5570 ϑ δ G' P φ v = 0) ∧
      ¬ ∀ (φ : A →ₐ[ℂ] ℂ) (v : Fin j → Fin p → ℂ), polynomial_rings_eq_lem_5570 ϑ δ G' P φ v = 0 := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    have h2 := fun r => Nat.find_min ex (m := r)
    generalize Nat.find ex = r at h2
    rcases r with _ | r
    · obtain ⟨φ, -⟩ := (dp ℂ E p _ A τ δ₀ δ y hb hr hδ 1 one_ne_zero).1
      exact fun h => ComplexAnalyticNs96.matrix_linear_ne_zero_of_matrix_lem_2 co S δ φ (h φ _)
    · exact h2 r r.lt_succ_self
  obtain ⟨x, hx⟩ : ∃ x : (A →ₐ[ℂ] ℂ) → (Fin j → Fin p) → ComplexAnalyticStruct16, ∀ φ I, x φ I = polynomial_rings_eq_lem_5570 ϑ δ G' P φ fun i => Pi.single (I i) 1 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ρ, I₀, IsCoreArithmeticExistsPred468, ⟨φ₀, l₀⟩, sp⟩ := inj_exists_of_matrix_lem x (by
    by_contra! h
    refine nz fun φ v => ?_
    rw [← complex_analytic_eq_lem_40, ComplexAnalyticNs96.sum_exists_lem_8]
    exact Finset.sum_eq_zero fun I _ => by rw [complex_analytic_eq_lem_40, ← hx, h, smul_zero])
  obtain ⟨W, hW⟩ : ∃ W : (A →ₐ[ℂ] ℂ) → ℝ, ∀ φ, W φ = matrixDetDef_84 fun a => x φ (I₀ a) := ⟨_, fun _ => rfl⟩
  have mvpoly_poly_eq_lem_1066 : ∀ φ I, ∃ c : Fin ρ → ℂ, 0 < W φ → ∑ a, c a • x φ (I₀ a) = x φ I := fun φ I => by
    by_cases h : 0 < W φ
    · exact (sp φ ((gp _ _ _).1.1 (hW φ ▸ h)) I).imp fun _ h _ => h
    · exact ⟨0, fun h' => (h h').elim⟩
  choose C hC using mvpoly_poly_eq_lem_1066
  have CoreArithmeticNs2152 : ∀ φ, 0 ≤ W φ := fun φ => hW φ ▸ (gp _ _ _).2.1
  have key := fun K : Fin ρ × Fin j → Fin p => matrix_linear_iff_lem_120 E p _ A τ δ₀ δ y hb hr hδ W
    (fun φ => (Matrix.of fun a => C φ fun i => K (a, i)).det) (2 * (B ^ (j + 1)) ^ (2 * ρ)) (c * (j + 1) * (2 * ρ))
    ⟨φ₀, hW φ₀ ▸ (gp _ _ _).1.2 l₀⟩ (fun φ R ArtinGaloisNs1956 hR => ⟨CoreArithmeticNs2152 φ, by
      have b : ∀ I : Fin ρ → Fin j → Fin p, matrixDetDef_84 (fun a => x φ (I a)) ≤ (B ^ (j + 1)) ^ (2 * ρ) * R ^ (c * (j + 1) * (2 * ρ)) :=
        fun I => (gp _ _ _).2.2.1.trans ((Finset.prod_le_prod₀ (fun a _ => sq_nonneg _) fun a _ => pow_le_pow_left₀
          (norm_nonneg _) ((congrArg norm (hx φ (I a))).trans_le (IsMvpolyPolyCardExistsPred10 φ R j (I a) ArtinGaloisNs1956 hR)) 2).trans_eq (by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring))
      have matrix_linear_eq_lem_4104 := b I₀
      rw [← hW] at matrix_linear_eq_lem_4104
      rcases (CoreArithmeticNs2152 φ).eq_or_lt with z | z
      · rw [← z] at matrix_linear_eq_lem_4104 ⊢
        rw [mul_zero, mul_assoc]
        positivity
      · have mvpoly_poly_eq_lem_1986 := b fun a i => K (a, i)
        have e := (gp _ _ fun a => x φ (I₀ a)).2.2.2.1 (Matrix.of fun a => C φ fun i => K (a, i))
        simp only [of_apply, hC φ _ z, ← hW] at e
        rw [add_mul, ← e]
        linarith⟩) (fun U Φ hs w m => by
      obtain ⟨IsNormLePred22, e⟩ := sh U Φ hs
      obtain ⟨n, T, matrix_linear_le_lem_368, inj, artin_galois_prop_lem_1672⟩ := S.iter.artin_galois_prop_lem_1672 p _ _ _ _ IsNormLePred22 w m
      choose η h_step_hyp_5670 eη using fun I : Fin j → Fin p => artin_galois_prop_lem_1672 j fun i => Pi.single (I i) 1
      have e1 : ∀ᶠ w' in 𝓝 w, ∀ I, x (Φ w') I = T w' (η I w') := by
        filter_upwards [eventually_all.2 eη, hs.1.mem_nhds m] with w' a b I
        rw [hx, ← e w' b, a]
      have e2 : ∀ᶠ w' in 𝓝 w, matrixDetDef_84 (fun a => T w' (η (I₀ a) w')) = W (Φ w') := e1.mono fun w' a => by
        simp only [hW, a]
      have c1 : ContinuousAt (fun w' => W (Φ w')) w := (polynomial_rings_eq_lem_78 matrix_linear_le_lem_368 fun a => (h_step_hyp_5670 (I₀ a)).continuousAt).congr e2
      refine ⟨c1, fun z => (IsSumZmodLePred8 matrix_linear_le_lem_368 gp inj (fun a => h_step_hyp_5670 (I₀ a)) (e2.self_of_nhds.trans z)).imp fun C h =>
        (h.and e2).mono fun w' a => a.2.ge.trans a.1, fun z => ⟨?_, fun t => ?_⟩⟩
      · refine sum_eq_of_diff_lem matrix_linear_le_lem_368 gp inj (fun a => h_step_hyp_5670 (I₀ a)) (z.trans_eq e2.self_of_nhds.symm) (fun a => h_step_hyp_5670 fun i => K (a, i)) ?_
        filter_upwards [e1, c1.eventually_const_lt z] with w' a b i
        simp only [← a]
        exact hC _ _ b
      · obtain ⟨g, D, a1, a2, a3⟩ := S.iter.last p _ _ _ _ IsNormLePred22 w m j ρ (fun a i => Pi.single (I₀ a i) 1)
          (fun a v₀ => (e w m _ _).trans (last _ _)) (by simpa only [e w m, ← hx, ← hW] using z) t
        have matrix_linear_eq_lem_9940 : ∀ᶠ s : ℂ in 𝓝 0, w + s • t ∈ U :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • t) 0).eventually_mem (hs.1.mem_nhds (by simpa using m))
        refine ⟨g, D, a1, a2.trans ?_, (a3.and matrix_linear_eq_lem_9940).mono fun s a => a.1.trans_eq ?_⟩
        · simp only [e _ matrix_linear_eq_lem_9940.self_of_nhds, ← hx, ← hW]
        · simp only [e _ a.2, ← hx, ← hW])
  choose f g matrixLinearDef_936 hg using key
  have coreArithmeticDef_570 : ∀ K, ∃ f' : A, (K = Function.uncurry I₀ → f' = ∏ K, g K) ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 →
      0 < W φ ∧ φ f' = φ (∏ K, g K) * (Matrix.of fun a => C φ fun i => K (a, i)).det := fun K => by
    have n : ∀ φ : A →ₐ[ℂ] ℂ, φ (∏ K, g K) ≠ 0 → φ (g K) ≠ 0 := fun φ h =>
      Finset.prod_ne_zero_iff.1 (map_prod φ g _ ▸ h) K (Finset.mem_univ K)
    by_cases h : K = Function.uncurry I₀
    · refine ⟨_, fun _ => rfl, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := (hg K φ (n φ h0)).1
      have e : (Matrix.of fun a => C φ fun i => K (a, i)) = 1 := Matrix.ext fun a => by
        refine (Fintype.linearIndependent_iffₛ.1 ((gp _ _ _).1.1 (hW φ ▸ z))) _ _ ((hC φ _ z).trans ?_)
        simp [h, one_apply]
      rw [e, det_one, mul_one]
    · refine ⟨f K * ∏ K' ∈ Finset.univ.erase K, g K', fun h' => (h h').elim, fun φ h0 => ⟨(hg K φ (n φ h0)).1, ?_⟩⟩
      have z := n φ h0
      rw [(hg K φ z).2, ← Finset.mul_prod_erase _ g (Finset.mem_univ K), map_mul, map_mul]
      field_simp
  choose f' h1 h2 using coreArithmeticDef_570
  refine ⟨j, ρ, fun φ => W φ / ‖φ (∏ K, g K)‖ ^ 2, f', ∏ K, g K, ⟨IsCoreArithmeticExistsPred468, Finset.prod_ne_zero_iff.2 fun K _ => matrixLinearDef_936 K, _, h1 _ rfl⟩,
    last, fun φ h0 => ?_⟩
  have z := (h2 (Function.uncurry I₀) φ h0).1
  have n : ‖φ (∏ K, g K)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨by positivity, fun v => Eq.trans ?_ (combinatorics_graph_prop_lem_6 gp (artin_galois_le_lem_818 ϑ δ G' P φ j) (fun a => x φ (I₀ a)) (C φ)
    (fun I => (hC φ I z).trans (hx φ I)) v).symm⟩
  simp only [convexMeasureDef_624, (h2 _ φ h0).2, mul_assoc, ← Finset.mul_sum, norm_mul, ← hW]
  field_simp

end ProjectiveVarieties
