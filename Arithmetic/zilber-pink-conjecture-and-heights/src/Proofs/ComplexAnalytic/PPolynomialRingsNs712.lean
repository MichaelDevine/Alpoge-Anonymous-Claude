import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.P
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428

def PolynomialRingsNs712 (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ MatrixLinearNs4, φ u ≤ C * Real.exp (C * u.im)

theorem exp_le_lem_56 {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem abs_le_of_exp_lem {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ MatrixLinearNs4, φ u ≤ C * Real.exp (C * u.im)) : PolynomialRingsNs712 φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (exp_le_lem_56 (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem PolynomialRingsNs712.mono {φ ψ : ℂ → ℝ} (h : PolynomialRingsNs712 ψ) (k : ∀ u ∈ MatrixLinearNs4, φ u ≤ ψ u) : PolynomialRingsNs712 φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem abs_eq_lem_242 (c : ℝ) : PolynomialRingsNs712 fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem PolynomialRingsNs712.add {φ ψ : ℂ → ℝ} (h : PolynomialRingsNs712 φ) (k : PolynomialRingsNs712 ψ) : PolynomialRingsNs712 fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := k
  refine ⟨C + D, add_nonneg h0 linear_recurrence_eq_lem_476, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, linear_recurrence_eq_lem_486 u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b linear_recurrence_eq_lem_476]

theorem PolynomialRingsNs712.mul {φ ψ : ℂ → ℝ} (h : PolynomialRingsNs712 φ) (k : PolynomialRingsNs712 ψ) (p : ∀ u, 0 ≤ ψ u) : PolynomialRingsNs712 fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := k
  have cd := mul_nonneg h0 linear_recurrence_eq_lem_476
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (linear_recurrence_eq_lem_486 u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem card_sum_mem_lem_68 {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, PolynomialRingsNs712 (φ i)) : PolynomialRingsNs712 fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_eq_lem_242 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem mvpoly_poly_norm_eq_lem_10 {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : PolynomialRingsNs712 fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    PolynomialRingsNs712 fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using abs_eq_lem_242 ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem norm_sum_le_lem_58 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : zmodDef_250 P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have convexMeasureDef_642 := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) convexMeasureDef_642
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) convexMeasureDef_642
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ convexMeasureDef_642)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have polynomial_rings_eq_lem_4406 := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have polynomial_rings_eq_lem_3516 : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 polynomial_rings_eq_lem_4406
  refine polynomial_rings_eq_lem_3516.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem matrix_linear_exists_of_poly_lem : IsPolyDiffExistsPred := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.core_arithmetic_prop_of_prime_lem_8
  have g1 : PolynomialRingsNs712 fun u => ‖(β u).1‖ := abs_le_of_exp_lem fun u hu => (hC u hu).1
  have g2 : PolynomialRingsNs712 fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := abs_le_of_exp_lem fun u hu => (hC u hu).2
  have coreArithmeticDef_2204 : ∀ j, PolynomialRingsNs712 fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((card_sum_mem_lem_68 (Finset.range (Q.P j).natDegree) _ fun i => mvpoly_poly_norm_eq_lem_10 g1 ((Q.P j).coeff i)).mul
      ((mvpoly_poly_norm_eq_lem_10 g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (abs_eq_lem_242 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := norm_sum_le_lem_58 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.matrix_linear_eq_lem_6810 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := card_sum_mem_lem_68 Finset.univ _ fun j : m => coreArithmeticDef_2204 (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := coreArithmeticDef_2204 (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem complex_analytic_eq_lem_702 : AnalyticConvexAbsStruct := by
  intro κ _ D f ho hc hf u v hu core_arithmetic_eq_lem_15176 hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have convexMeasureDef_642 : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [convexMeasureDef_642]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (core_arithmetic_eq_lem_15176.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have CoreArithmeticNs1898 : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (convexMeasureDef_642 ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := CoreArithmeticNs1898.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [convexMeasureDef_642]; exact hxu)] at this
  exact hx.2 (convexMeasureDef_642 ▸ this : f x = 0)

theorem complex_analytic_eq_lem_332 : IsComplexAnalyticEqPred96 := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (complexAnalyticDef_106 G × PolynomialRingsNs1822 G × PolynomialRingsNs1822 G))
  let X : complexAnalyticDef_90 G → m ⊕ Option (complexAnalyticDef_106 G × PolynomialRingsNs1822 G × PolynomialRingsNs1822 G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have coreArithmeticDef_1512 : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : complexAnalyticDef_90 G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, complexAnalyticDef_36 γ v ∈ C.W := fun γ hγ v core_arithmetic_eq_lem_15176 =>
    (coreArithmeticDef_1512 _).2 ⟨(U.schemes_curves_eq_lem_248 γ hγ v (C.sub core_arithmetic_eq_lem_15176)).1, by rw [(hI γ hγ v core_arithmetic_eq_lem_15176).1]; exact ((coreArithmeticDef_1512 v).1 core_arithmetic_eq_lem_15176).2⟩
  let U' : MatrixLinearNs1134 G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      schemes_curves_eq_lem_3268 := fun γ hγ v core_arithmetic_eq_lem_15176 => U.schemes_curves_eq_lem_3268 γ hγ v (C.sub core_arithmetic_eq_lem_15176)
      schemes_curves_eq_lem_248 := fun γ hγ v core_arithmetic_eq_lem_15176 => ⟨st γ hγ v core_arithmetic_eq_lem_15176, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.schemes_curves_eq_lem_248 γ hγ v (C.sub core_arithmetic_eq_lem_15176)).2, (hI γ hγ v core_arithmetic_eq_lem_15176).1, (hI γ hγ v core_arithmetic_eq_lem_15176).2]⟩
      matrix_linear_eq_lem_6810 := fun v core_arithmetic_eq_lem_15176 => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v (C.sub core_arithmetic_eq_lem_15176)) j
        · exact (hδ v (C.sub core_arithmetic_eq_lem_15176)).inv ((coreArithmeticDef_1512 v).1 core_arithmetic_eq_lem_15176).2
        · exact C.prop_fld_1390 p.1 p.2.1 p.2.2 v core_arithmetic_eq_lem_15176
      core_arithmetic_eq_lem_19028 := fun v core_arithmetic_eq_lem_15176 => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.artin_galois_eq_lem_7100 v core_arithmetic_eq_lem_15176⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v core_arithmetic_eq_lem_15176 => (coreArithmeticDef_1512 v).2 ⟨a1 core_arithmetic_eq_lem_15176.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v core_arithmetic_eq_lem_15176 hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := core_arithmetic_eq_lem_15176.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub core_arithmetic_eq_lem_15176) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (complexAnalyticDef_36 γ v)‖
          have mvpoly_poly_eq_lem_1986 := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at mvpoly_poly_eq_lem_1986
          have polynomial_rings_eq_lem_4406 : ‖δ v‖⁻¹ ≤ M := by simpa [X] using mvpoly_poly_eq_lem_1986
          rw [(hI γ hγ v core_arithmetic_eq_lem_15176).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((coreArithmeticDef_1512 v).1 core_arithmetic_eq_lem_15176).2)).1 polynomial_rings_eq_lem_4406 }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : ComplexAnalyticNs122 U' v1 :=
    { IsPrimeAbsMemPred := C.IsPrimeAbsMemPred
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      val_fld_4678 := fun i j => (C.val_fld_4678 i j).mono C.sub
      zmod_eq_lem_226 := fun γ hγ v core_arithmetic_eq_lem_15176 => C.zmod_eq_lem_226 γ hγ v (C.sub core_arithmetic_eq_lem_15176)
      flag := fun v core_arithmetic_eq_lem_15176 => C.flag v (C.sub core_arithmetic_eq_lem_15176)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      artin_galois_eq_lem_7100 := by simpa only [hx2] using C.artin_galois_eq_lem_7100
      analytic_fld_6 := C.analytic_fld_6
      ne := C.ne
      prop_fld_1390 := C.prop_fld_1390
      conn := by simpa only [hx2] using C.conn
      abs_eq_lem_1334 := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.abs_eq_lem_1334 j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v core_arithmetic_eq_lem_15176 => ((coreArithmeticDef_1512 v).1 core_arithmetic_eq_lem_15176).2
        · exact C.prop_fld_1152 p.1 p.2.1 p.2.2
      prop_fld_1152 := by simpa only [hx2] using C.prop_fld_1152 }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem complex_analytic_eq_lem_430 : IsAnalyticAbsExistsPred4 := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    schemes_curves_eq_lem_3268 := fun γ hγ v core_arithmetic_eq_lem_15176 => U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176.1
    schemes_curves_eq_lem_248 := fun γ hγ v core_arithmetic_eq_lem_15176 => ⟨⟨(U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176.1).1, by rw [(hI γ hγ v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2).1]; exact core_arithmetic_eq_lem_15176.2⟩, by
      simp only [(U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176.1).2, (hI γ hγ v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2).1, (hI γ hγ v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2).2]⟩
    matrix_linear_eq_lem_6810 := fun v core_arithmetic_eq_lem_15176 => AnalyticAt.pi ?_
    core_arithmetic_eq_lem_19028 := fun v core_arithmetic_eq_lem_15176 => let ⟨f, hf⟩ := U.core_arithmetic_eq_lem_19028 v core_arithmetic_eq_lem_15176.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176.1) j
    · exact (hδ v core_arithmetic_eq_lem_15176.1).inv core_arithmetic_eq_lem_15176.2
    · exact analyticAt_pi_iff.1 (hψ v core_arithmetic_eq_lem_15176) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v core_arithmetic_eq_lem_15176 => ⟨a1 core_arithmetic_eq_lem_15176.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v core_arithmetic_eq_lem_15176 hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := core_arithmetic_eq_lem_15176.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v core_arithmetic_eq_lem_15176.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (complexAnalyticDef_36 γ v)‖
      have polynomial_rings_eq_lem_4406 : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 core_arithmetic_eq_lem_15176.2)).1 polynomial_rings_eq_lem_4406

theorem mvpoly_poly_eq_lem_680 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem complex_analytic_eq_of_mvpoly_poly_lem_22 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => zmodDef_250 P (ξ y) (φ y)) v := by
  simp only [zmodDef_250, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (mvpoly_poly_eq_lem_680 h _).fun_mul (k.fun_pow i)

theorem complex_analytic_eq_lem_52 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : ComplexAnalyticNs22 D ξ φ) (e : d' ≃ d) :
    ComplexAnalyticNs22 D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, zmodDef_250, zmodDef_250, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem complex_analytic_eq_lem_932 {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : ComplexAnalyticNs160 D ξ) (e : d' ≃ d) :
    ComplexAnalyticNs160 D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem artin_galois_eq_zero_lem_192 {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : zmodDef_250 P w y = 0) : zmodDef_250 Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => zmodDef_250 R w y) hc
  simp only [zmodDef_250, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : MatrixLinearNs1134 G m)

theorem deriv_inj_eventually_lem (f : complexAnalyticDef_106 G → m) {v : complexAnalyticDef_90 G} (core_arithmetic_eq_lem_15176 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) (f p)

theorem core_arithmetic_iff_lem_874 (val_fld_2152 : DerivInjStruct) (f : complexAnalyticDef_106 G → m) {v : complexAnalyticDef_90 G} (core_arithmetic_eq_lem_15176 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : complexAnalyticDef_90 G → complexAnalyticDef_90 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := val_fld_2152 _ _ v (deriv_inj_eventually_lem U f core_arithmetic_eq_lem_15176) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact core_arithmetic_eq_lem_15176))
end

theorem complex_analytic_exists_of_deriv_inj_lem : IsComplexAnalyticEqPred102 := by
  intro fill val_fld_2152 f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, core_arithmetic_eq_lem_15176, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => mvpoly_poly_eq_lem_680 (U.matrix_linear_eq_lem_6810 y hy) b) hc core_arithmetic_eq_lem_15176 ?_
    filter_upwards [(mvpoly_poly_eq_lem_680 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds core_arithmetic_eq_lem_15176] with y core_arithmetic_le_lem_1694 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left core_arithmetic_le_lem_1694
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (complexAnalyticDef_106 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (complexAnalyticDef_106 G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (complex_analytic_eq_lem_932 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => complex_analytic_eq_lem_52 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := core_arithmetic_iff_lem_874 U val_fld_2152 f hv1 hi
    refine artin_galois_eq_zero_lem_192 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, zmodDef_250 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, zmodDef_250, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v core_arithmetic_eq_lem_15176 => ?_)
    rw [← ev]
    exact hP v core_arithmetic_eq_lem_15176
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.matrix_linear_eq_lem_6810.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v core_arithmetic_eq_lem_15176 (ball_subset_closedBall b)
    exact ⟨_, k, (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).2⟩
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ -
    let L : (Fin (Fintype.card (complexAnalyticDef_106 G)) → ℂ) →L[ℂ] complexAnalyticDef_90 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using core_arithmetic_eq_lem_15176)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.matrix_linear_eq_lem_6810 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', core_arithmetic_le_lem_4728⟩ := U.core_arithmetic_eq_lem_19028 v core_arithmetic_eq_lem_15176
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at core_arithmetic_le_lem_4728
    rw [d2.fderiv]
    intro a b k
    have linear_recurrence_eq_lem_486 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have linear_recurrence_eq_lem_500 : L a = L b := core_arithmetic_le_lem_4728 (by simp only [ContinuousLinearMap.comp_apply, linear_recurrence_eq_lem_486])
    funext i
    simpa [L] using congrFun linear_recurrence_eq_lem_500 (e i)

theorem complex_analytic_eq_of_analytic_deriv_lem : IsComplexAnalyticEqPred208 := by
  intro val_fld_4862 val_fld_6506 val_fld_2152 c1 f1 f2 linear_recurrence_eq_lem_228 IsMvpolyPolyCoeffNeZeroPred complex_analytic_prop_of_mvpoly_poly_lem_14 G m _ U P f IsConvexMeasureExistsPred82 hc
  have part : ∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (val_fld_4862 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (IsConvexMeasureExistsPred82.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : ComplexAnalyticNs160 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := complex_analytic_eq_lem_932 s1 s.equivFin.symm
    have t2 : ∀ j, ComplexAnalyticNs22 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      complex_analytic_eq_lem_52 (s2 j) s.equivFin.symm
    choose R MatrixLinearNs1918 hR using t2
    obtain ⟨Q, hQ⟩ := val_fld_6506 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [MatrixLinearNs1918 j, j.elim])
    have witt_subspace_eq_lem_336 : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, zmodDef_250 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      complex_analytic_eq_zero_of_mvpoly_poly_lem k (hR j z hz)
    obtain ⟨polynomial_rings_lt_lem_158, σ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := linear_recurrence_eq_lem_228 G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) IsConvexMeasureExistsPred82.2.subset witt_subspace_eq_lem_336 fun w hw => by
      obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 witt_subspace_eq_lem_336 w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩
    have le : s.card ≤ Fintype.card (complexAnalyticDef_106 G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 :=
        (analyticAt_fst.comp mvpoly_poly_eq_lem_1986).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ polynomial_rings_eq_lem_4406.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) polynomial_rings_lt_lem_158 d2 d1).unique
        ((hasFDerivAt_id polynomial_rings_lt_lem_158).congr_of_eventuallyEq (polynomial_rings_eq_lem_4406.mono fun w hw => hw.2.2))
      have core_arithmetic_le_lem_4728 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) polynomial_rings_lt_lem_158) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) polynomial_rings_lt_lem_158).toLinearMap) core_arithmetic_le_lem_4728
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (complexAnalyticDef_106 G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, MatrixLinearNs2180, hT⟩ := (f2 m _ P i IsConvexMeasureExistsPred82.1 t1 fun j => ⟨R j, MatrixLinearNs1918 j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => MatrixLinearNs2180
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have matrix_linear_mem_lem_1776 := (MvPolynomial.mem_zeroLocus_iff.1 (IsConvexMeasureExistsPred82.2.superset ⟨v, core_arithmetic_eq_lem_15176, rfl⟩)) _ hT
    rw [zmodDef_250, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← matrix_linear_mem_lem_1776,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R MatrixLinearNs1918 hR using part
  obtain ⟨Q, hQ⟩ := val_fld_6506 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [MatrixLinearNs1918 j, j.elim])
  have IsSubmoduleMatrixMatrixIffPred : ∀ p ∈ IsMvpolyPolyAbsEventuallyPred U Q, CoreArithmeticOneNs U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, MatrixLinearNs2180, hT⟩ := complex_analytic_prop_of_mvpoly_poly_lem_14 G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : WittSubspaceNs134 G (complexAnalyticDef_106 G) Empty => p.2.1) (hφ _ (IsSubmoduleMatrixMatrixIffPred p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (IsSubmoduleMatrixMatrixIffPred p hp).2.1) fun β hβ => ht _ (IsMvpolyPolyCoeffNeZeroPred G m _ Empty U Q _ β IsSubmoduleMatrixMatrixIffPred hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) MatrixLinearNs2180,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => zmodDef_250 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v core_arithmetic_eq_lem_15176 => complex_analytic_eq_of_mvpoly_poly_lem_22 (deriv_inj_eventually_lem U f core_arithmetic_eq_lem_15176) (hφ v core_arithmetic_eq_lem_15176) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := core_arithmetic_iff_lem_874 U val_fld_2152 f hv1 hi
  filter_upwards [a1, (deriv_inj_eventually_lem U f hv1).continuousAt.eventually a2.eventually_nhds] with v mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  simp only [zmodDef_250, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    polynomial_rings_eq_lem_4406.self_of_nhds.1.prod analyticAt_const, by simp only [mvpoly_poly_eq_lem_1986], ?_⟩
  filter_upwards [polynomial_rings_eq_lem_4406, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact complex_analytic_eq_zero_of_mvpoly_poly_lem k this
  · exact j.elim

end OptimalSubvarieties.MatrixLinearNs1428.P
