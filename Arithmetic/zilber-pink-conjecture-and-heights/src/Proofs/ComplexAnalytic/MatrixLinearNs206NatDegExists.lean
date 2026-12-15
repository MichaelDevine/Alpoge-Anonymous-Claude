import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
import Proofs.MatrixLinear.MatrixLinearNs206ArtinGaloisNs2220
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372 MatrixLinearNs2372.CurveReduction Filter Topology MvPolynomial
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 Le)
open ArtinGaloisNs298.H (mvpoly_poly_eq_lem_10)
variable {ι σ : Type}

theorem nat_deg_exists_lem [Fintype σ] (Q : Set (ℂ → ℂ)) (h : ∀ φ ∈ Q, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ ∃ a ψ : σ → ℂ → ℂ,
    (∀ s, AnalyticAt ℂ (a s) 0 ∧ ψ s ∈ Q) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), deriv φ t = ∑ s, a s t * ψ s t) :
    ∀ φ ∈ Q, ∀ᶠ t in 𝓝 (0 : ℂ), φ t = 0 := by
  have key : ∀ n : ℕ, ∀ φ ∈ Q, (n : ℕ∞) ≤ analyticOrderAt φ 0 := by
    intro n
    induction n with
    | zero => exact fun _ _ => bot_le
    | succ n ih =>
      intro φ hφ
      obtain ⟨h1, h2, a, ψ, h3, h4⟩ := h φ hφ
      have a1 := h1.analyticOrderAt_deriv_add_one
      simp only [h2, sub_zero] at a1
      rw [← a1, Nat.cast_succ]
      gcongr
      choose G g1 g2 using fun s => (natCast_le_analyticOrderAt (h _ (h3 s).2).1).1 (ih _ (h3 s).2)
      refine (natCast_le_analyticOrderAt h1.deriv).2 ⟨fun t => ∑ s, a s t * G s t,
        Finset.analyticAt_fun_sum _ fun s _ => (h3 s).1.mul (g1 s), ?_⟩
      filter_upwards [h4, eventually_all.2 g2] with t t1 t2
      simp only [t1, t2, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact fun φ hφ => analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => key n φ hφ)

theorem has_deriv_eq_of_mvpoly_poly_lem_10 [Fintype ι] {y : ℂ → ι → ℂ} {w : ι → ℂ} {t : ℂ} (h : HasDerivAt y w t) (f : MvPolynomial ι ℤ) :
    HasDerivAt (fun s => aeval (y s) f) (val_iff_lem_160 (y t) w f) t := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, mvpoly_poly_eq_zero_lem_136]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add, matrix_eq_lem_1552]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, witt_subspace_ne_zero_lem_262, aeval_X, deriv_eq_lem_666]
    exact (hp.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv (by ring)
theorem mvpoly_poly_cont_eq_lem_6 [Fintype ι] {y : ℂ → ι → ℂ} (h : AnalyticAt ℂ y 0) (f : MvPolynomial ι ℤ) :
    AnalyticAt ℂ (fun s => aeval (y s) f) 0 := Complex.analyticAt_iff_eventually_differentiableAt.2
  ((Complex.analyticAt_iff_eventually_differentiableAt.1 h).mono fun _ a => (has_deriv_eq_of_mvpoly_poly_lem_10 a.hasDerivAt f).differentiableAt)
theorem core_arithmetic_iff_lem_942 {F : Type} [Field F] {X X' Z : ℕ} {z : ι → F} {I : σ → ι} {P} (h : CoreArithmeticNs812 X Z z I P) (l : X ≤ X') : CoreArithmeticNs812 X' Z z I P :=
  ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
theorem mvpoly_poly_le_lem_8 {X : ℕ} (h : ContainsSpecialLinear X) : X + X * X ≤ absDef_436 4 X := ((Le.coreArithmeticDef_56 le_rfl).add ((Le.coreArithmeticDef_56 (j := 2) le_rfl).mul (Le.coreArithmeticDef_56 le_rfl))) h
theorem complex_analytic_eq_of_mvpoly_poly_lem_42 [Fintype ι] {k : OptimalSubvarieties.MatrixLinearNs1842.AlgClosureLoc10} (z : ι → k) (f : MvPolynomial ι ℤ) : aeval (mvpoly_poly_eq_lem_10 z) f = ((aeval z f : k) : ℂ) :=
  (matrix_linear_eq_of_mvpoly_poly_lem_400 (v := z) (algebraMap k ℂ) f).1.symm

theorem complex_analytic_le_lem_28 (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs1854) (gen : PolynomialRingsNs1888) : MvpolyPolyHasDerivStruct := by
  intro ι _ k X Y z 𝒟 c st sz tan y sumDef_200 hy f hf linear_recurrence_eq_lem_96
  have idealDef_14 : X ≤ Y := (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X).trans st.le
  have coreArithmeticDef_1234 := st.matrix_linear_mem_of_mvpoly_poly_lem_134.mono idealDef_14
  obtain ⟨ρ, n, J, I, P, -, ch, -⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 (γ := Empty) st.artin_galois_exists_of_submodule_lem (le_trans (by norm_num) st.matrix_linear_mem_of_mvpoly_poly_lem_134)
    (idealDef_14.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 40 Y)) Empty.elim
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := gen _ _ k (absDef_436 5 Y) _ z _ P (core_arithmetic_iff_lem_942 ch ((mvpoly_poly_le_lem_8 st.matrix_linear_mem_of_mvpoly_poly_lem_134).trans (st.le.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 5 Y))))
    (coreArithmeticDef_1234.absDef_436 5) (st.card.trans (idealDef_14.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 5 Y))) (by rw [CoreArithmeticNs1418.abs_le_lem_1250]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by norm_num) Y)
  replace matrix_linear_ne_zero_lem_334 := matrix_linear_ne_zero_lem_334 𝒟 fun j => core_arithmetic_exists_lem_182 _ (fun t r r1 r2 => ?_) (by
    rw [mvpoly_poly_deriv_eq_lem_196]; exact tan _ (artin_galois_prop_of_mvpoly_poly_lem_46 ((ch.sz j).mono (mvpoly_poly_le_lem_8 st.matrix_linear_mem_of_mvpoly_poly_lem_134)) _) (by rw [aeval_rename, ch.root]))
  · have wittSubspaceDef_750 : AnalyticAt ℂ y 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 (hy.mono fun _ a => a.differentiableAt)
    refine nat_deg_exists_lem (σ := Unit) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, core_arithmetic_exists_lem_182 f (hf.mono (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 5 Y)) linear_recurrence_eq_lem_96, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨mvpoly_poly_cont_eq_lem_6 wittSubspaceDef_750 f, by simp only [sumDef_200, complex_analytic_eq_of_mvpoly_poly_lem_42, witt_subspace_eq_lem_336 f hf, ZeroMemClass.coe_zero], fun _ _ => c, _,
      fun _ => ⟨analyticAt_const, _, matrix_linear_ne_zero_lem_334 f hf, rfl⟩, hy.mono fun t ht => ?_⟩
    rw [(has_deriv_eq_of_mvpoly_poly_lem_10 ht f).deriv, Fintype.sum_unique]
    simp only [mvpoly_poly_deriv_eq_lem_196]
    simp only [val_iff_lem_160, Finset.mul_sum, mul_assoc]
  rw [deriv_sum_le_of_mvpoly_poly_lem, map_sum]
  refine (norm_sum_le_of_le _ fun l _ => MatrixLinearNs1270.mul (sz l) ((core_arithmetic_ne_zero_lem_70 _ _ _ _ l).1
    (artin_galois_prop_of_mvpoly_poly_lem_46 ((ch.sz j).mono ((mvpoly_poly_le_lem_8 st.matrix_linear_mem_of_mvpoly_poly_lem_134).trans st.le)) _)) t r r1 r2).trans ?_
  have a : ∀ j, Le j Y Y := fun _ => Le.coreArithmeticDef_56 le_rfl
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ one_le_two (((a 4).add ((a 3).add ((a 2).add (a 2)))) coreArithmeticDef_1234)))
    (pow_le_pow_right₀ r1 (((a 4).add (a 4)) coreArithmeticDef_1234)) (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
  rw [pow_add, pow_add, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (st.card.trans idealDef_14).trans Nat.lt_two_pow_self.le)
    (by clear * -; positivity)

theorem artin_galois_prop_of_poly_coeff_lem_4 [Fintype σ] (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (P : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ) (h0 : aeval x P = 0)
    (h1 : aeval x (pderiv none P) ≠ 0) : ∃ η : (σ → ℂ) → ℂ, AnalyticAt ℂ η (x ∘ some) ∧ η (x ∘ some) = x none ∧
      (∀ᶠ w in 𝓝 (x ∘ some), aeval (fun o : Option σ => o.elim (η w) w) P = 0) ∧
      ∀ᶠ p in 𝓝 (x ∘ some, x none), aeval (fun o : Option σ => o.elim p.2 p.1) P = 0 → p.2 = η p.1 := by
  have e : ∀ (f : MvPolynomial (Option σ) ℤ) (x : Option σ → ℂ),
      MatrixLinearNs1428.zmodDef_250 ((U f).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) = aeval x f := fun f x => by
    rw [mvpoly_poly_deriv_lt_lem_26, MatrixLinearNs1428.zmodDef_250, Polynomial.map_map, Polynomial.eval_map]
    congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [artin_galois_iff_of_mvpoly_poly_lem_54]
  obtain ⟨η, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := c0 σ ((U P).map (MvPolynomial.map (Int.castRingHom ℂ))) (x ∘ some) (x none) (by rwa [e])
    (by rwa [Polynomial.derivative_map, ← mvpoly_poly_deriv_lt_lem_10, e])
  exact ⟨η, a1, a2, a3.mono fun w h => (e P _).symm.trans h, polynomial_rings_le_lem_1128.mono fun p h h' => h ((e P _).trans h')⟩

theorem complex_analytic_le_lem_48 (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (gen : PolynomialRingsNs1888) : MatrixLinearStruct230 := by
  intro γ ν _ _ k X Y κ x st v core_arithmetic_eq_lem_15176
  have idealDef_14 : X ≤ Y := (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X).trans st.le
  have IsMatrixSumEqPred2 := (mvpoly_poly_le_lem_8 st.matrix_linear_mem_of_mvpoly_poly_lem_134).trans st.le
  obtain ⟨ρ, n, J, I₀, P, Q, ch, matrix_linear_prop_of_prime_lem_26⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 st.artin_galois_exists_of_submodule_lem (le_trans (by norm_num) st.matrix_linear_mem_of_mvpoly_poly_lem_134) (idealDef_14.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 40 Y))
    (Sum.inl : γ → γ ⊕ ν)
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -, core_arithmetic_exists_lem_1208⟩ := gen _ _ k Y _ _ _ P (core_arithmetic_iff_lem_942 ch IsMatrixSumEqPred2) (st.matrix_linear_mem_of_mvpoly_poly_lem_134.mono idealDef_14) (st.card.trans idealDef_14)
    (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by norm_num) Y)
  rw [matrix_linear_iff_lem_1184] at core_arithmetic_eq_lem_15176
  obtain ⟨z, hz⟩ : ∃ z, z = Sum.elim κ x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Sum.elim (0 : γ → k) v := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = Sum.elim J (Sum.inl ∘ I₀) := ⟨_, rfl⟩
  rw [← hz] at ch matrix_linear_prop_of_prime_lem_26 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 core_arithmetic_eq_lem_15176
  rw [← hw] at core_arithmetic_eq_lem_15176
  rw [← hI] at ch core_arithmetic_exists_lem_1208
  have artin_galois_exists_lem_382 : ∀ {a : k}, a ≠ 0 → (a : ℂ) ≠ 0 := fun h e => h (ZeroMemClass.coe_eq_zero.1 e)
  choose η e1 e2 matrix_linear_eq_lem_9940 _ using fun j => artin_galois_prop_of_poly_coeff_lem_4 c0 (P j) (mvpoly_poly_eq_lem_10 (z ∘ polynomial_rings_exists_lem_684 I j)) (by rw [complex_analytic_eq_of_mvpoly_poly_lem_42, ch.root, ZeroMemClass.coe_zero])
    (by rw [complex_analytic_eq_of_mvpoly_poly_lem_42]; exact artin_galois_exists_lem_382 (ch.sep j))
  let l : ℂ → Fin ρ ⊕ Fin n → ℂ := fun t s => z (I s) + t * w (I s)
  have convexMeasureDef_642 : l 0 = fun s => (z (I s) : ℂ) := funext fun s => by simp [l]
  have la : AnalyticAt ℂ l 0 := analyticAt_pi_iff.2 fun s => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have lt : Tendsto l (𝓝 0) (𝓝 fun s => (z (I s) : ℂ)) := convexMeasureDef_642 ▸ la.continuousAt.tendsto
  obtain ⟨y, hy⟩ : ∃ y : ℂ → γ ⊕ ν → ℂ, ∀ t j, y t j = η j (l t) := ⟨_, fun _ _ => rfl⟩
  have wittSubspaceDef_750 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun j => by
    simp only [hy]; exact (e1 j).comp_of_eq la convexMeasureDef_642
  have sumDef_200 : y 0 = mvpoly_poly_eq_lem_10 z := funext fun j => by rw [hy, convexMeasureDef_642]; exact e2 j
  have r1 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (fun o : Option (Fin ρ ⊕ Fin n) => o.elim (y t j) (l t)) (P j) = 0 :=
    eventually_all.2 fun j => by
      simp only [hy]; exact lt.eventually (matrix_linear_eq_lem_9940 j)
  have r2 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s, y t (I s) = l t s := r1.mono fun t h s => by
    simpa [ch.free, sub_eq_zero] using h (I s)
  have matrix_linear_le_lem_238 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, aeval (y t) (rename (polynomial_rings_exists_lem_684 I j) (P j)) = 0 := (r1.and r2).mono fun t h j => by
    rw [aeval_rename, ← h.1 j]
    congr 2
    funext o
    cases o
    exacts [rfl, h.2 _]
  have pa : ∀ j, AnalyticAt ℂ (fun t => aeval (y t ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j))) 0 := fun j => by
    simpa only [aeval_rename] using mvpoly_poly_cont_eq_lem_6 wittSubspaceDef_750 (rename (polynomial_rings_exists_lem_684 I j) (pderiv none (P j)))
  have p0 : ∀ j, aeval (y 0 ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0 := fun j => by
    rw [sumDef_200]; exact (complex_analytic_eq_of_mvpoly_poly_lem_42 (z ∘ polynomial_rings_exists_lem_684 I j) _).trans_ne (artin_galois_exists_lem_382 (ch.sep j))
  have matrix_linear_le_lem_1950 := eventually_all.2 fun j => (pa j).continuousAt.eventually_ne (p0 j)
  have IsSubmoduleMatrixMatrixIffPred : ∀ (a u : γ ⊕ ν → ℂ) j, aeval (a ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)) ≠ 0 → val_iff_lem_160 a u (rename (polynomial_rings_exists_lem_684 I j) (P j)) = 0 →
      u j = ∑ s, u (I s) * sumDef a I P s j := fun a u j h1 h2 => by
    rw [deriv_sum_eq_of_mvpoly_poly_lem_40] at h2
    simp only [sumDef, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
    exact eq_div_of_mul_eq h1 (eq_neg_of_add_eq_zero_left h2)
  have val_fld_864 : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt y (fun j => ∑ s, w (I s) * sumDef (y t) I P s j) t := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.1 wittSubspaceDef_750, r2.eventually_nhds, matrix_linear_le_lem_238.eventually_nhds, matrix_linear_le_lem_1950]
      with t t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352
    obtain ⟨u, hu⟩ : ∃ u, HasDerivAt y u t := ⟨_, t1.hasDerivAt⟩
    have a1 : ∀ s, u (I s) = w (I s) := fun s => by
      have a2 : HasDerivAt (fun t => l t s) (w (I s)) t := (hasDerivAt_mul_const (w (I s) : ℂ)).const_add (z (I s) : ℂ)
      have a3 : (fun t => y t (I s)) =ᶠ[𝓝 t] fun t => l t s := t2.mono fun _ h => h s
      exact (hasDerivAt_pi.1 hu (I s)).unique (a2.congr_of_eventuallyEq a3)
    refine hu.congr_deriv (funext fun j => ?_)
    have polynomial_rings_le_lem_1128 : (fun t => aeval (y t) (rename (polynomial_rings_exists_lem_684 I j) (P j))) =ᶠ[𝓝 t] fun _ => 0 := matrix_linear_le_lem_2088.mono fun _ h => h j
    simpa only [a1] using IsSubmoduleMatrixMatrixIffPred _ u j (matrix_linear_lt_lem_352 j) ((has_deriv_eq_of_mvpoly_poly_lem_10 hu _).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq polynomial_rings_le_lem_1128))
  have prop_fld_2136 : ∀ f, CoreArithmeticNs3798 Y f → aeval z f = 0 → ∀ᶠ t in 𝓝 (0 : ℂ), aeval (y t) f = 0 := fun f s linear_recurrence_eq_lem_96 => by
    refine nat_deg_exists_lem (σ := Fin ρ ⊕ Fin n) ((fun f s => aeval (y s) f) '' q) ?_ _ ⟨f, core_arithmetic_exists_lem_182 f s linear_recurrence_eq_lem_96, rfl⟩
    rintro _ ⟨f, hf, rfl⟩
    choose f' g1 g2 using fun s => core_arithmetic_exists_lem_1208 s f hf
    refine ⟨mvpoly_poly_cont_eq_lem_6 wittSubspaceDef_750 f, by simp only [sumDef_200, complex_analytic_eq_of_mvpoly_poly_lem_42, witt_subspace_eq_lem_336 f hf, ZeroMemClass.coe_zero],
      fun s t => w (I s) * (∏ j, aeval (y t ∘ polynomial_rings_exists_lem_684 I j) (pderiv none (P j)))⁻¹, _, fun s => ⟨analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun j _ => pa j).inv (Finset.prod_ne_zero_iff.2 fun j _ => p0 j)), _, g1 s, rfl⟩,
      (val_fld_864.and matrix_linear_le_lem_1950).mono fun t ht => ?_⟩
    simp only [(has_deriv_eq_of_mvpoly_poly_lem_10 ht.1 f).deriv, fun s => g2 s ℂ (y t) ht.2, mul_assoc,
      inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.2 fun j _ => ht.2 j)]
    simp only [val_iff_lem_160, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have prop_fld_1418 : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ c, y t (.inl c) = κ c := eventually_all.2 fun c => by
    obtain ⟨θ, -, a2, -, polynomial_rings_le_lem_1128⟩ := artin_galois_prop_of_poly_coeff_lem_4 c0 (Q c) (mvpoly_poly_eq_lem_10 ((z ∘ Sum.inl) ∘ polynomial_rings_exists_lem_684 I₀ c))
      (by rw [complex_analytic_eq_of_mvpoly_poly_lem_42, matrix_linear_prop_of_prime_lem_26.root, ZeroMemClass.coe_zero]) (by rw [complex_analytic_eq_of_mvpoly_poly_lem_42]; exact artin_galois_exists_lem_382 (matrix_linear_prop_of_prime_lem_26.sep c))
    have polynomial_rings_le_lem_1056 : Tendsto (fun t => y t (.inl c)) (𝓝 0) (𝓝 (y 0 (.inl c))) :=
      (analyticAt_pi_iff.1 wittSubspaceDef_750 (.inl c)).continuousAt.tendsto
    rw [sumDef_200] at polynomial_rings_le_lem_1056
    filter_upwards [(tendsto_const_nhds.prodMk_nhds polynomial_rings_le_lem_1056).eventually polynomial_rings_le_lem_1128, r2, prop_fld_2136 (rename (Sum.inl ∘ polynomial_rings_exists_lem_684 I₀ c) (Q c))
      (artin_galois_prop_of_mvpoly_poly_lem_46 ((matrix_linear_prop_of_prime_lem_26.sz c).mono IsMatrixSumEqPred2) _) (by rw [aeval_rename]; exact matrix_linear_prop_of_prime_lem_26.root c)] with t t1 t2 matrix_linear_le_lem_2088
    refine (t1 ?_).trans (a2.trans (by rw [hz]; rfl))
    rw [← matrix_linear_le_lem_2088, aeval_rename]
    congr 2
    funext o
    cases o with
    | none => rfl
    | some s =>
      have := t2 (.inr s)
      simp only [l, hI, hw, Sum.elim_inr, Function.comp_apply, Sum.elim_inl, Pi.zero_apply, ZeroMemClass.coe_zero,
        mul_zero, add_zero] at this
      exact this.symm
  refine ⟨fun t i => y t (.inr i), analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 wittSubspaceDef_750 _,
    funext fun i => by simp only [sumDef_200, hz]; rfl, hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 val_fld_864.self_of_nhds _).congr_deriv ?_,
    fun f s linear_recurrence_eq_lem_96 => ?_⟩
  · refine (IsSubmoduleMatrixMatrixIffPred (y 0) (mvpoly_poly_eq_lem_10 w) _ (p0 _) ?_).symm.trans (by rw [hw]; rfl)
    rw [sumDef_200]
    refine (matrix_linear_eq_of_mvpoly_poly_lem_400 (algebraMap k ℂ) _).2.symm.trans ?_
    rw [core_arithmetic_eq_lem_15176 _ (artin_galois_prop_of_mvpoly_poly_lem_46 ((ch.sz _).mono (mvpoly_poly_le_lem_8 st.matrix_linear_mem_of_mvpoly_poly_lem_134)) _) (by rw [aeval_rename, ch.root]), map_zero]
  · rw [show Sum.elim (mvpoly_poly_eq_lem_10 κ) (mvpoly_poly_eq_lem_10 x) = mvpoly_poly_eq_lem_10 z from funext (by rw [hz]; rintro (_ | _) <;> rfl), complex_analytic_eq_of_mvpoly_poly_lem_42] at linear_recurrence_eq_lem_96
    filter_upwards [prop_fld_2136 f s (ZeroMemClass.coe_eq_zero.1 linear_recurrence_eq_lem_96), prop_fld_1418] with t t1 t2
    rw [← t1]
    congr 2
    funext j
    rcases j with c | i
    exacts [(t2 c).symm, rfl]

end ArtinGaloisNs298.MatrixLinearNs206
