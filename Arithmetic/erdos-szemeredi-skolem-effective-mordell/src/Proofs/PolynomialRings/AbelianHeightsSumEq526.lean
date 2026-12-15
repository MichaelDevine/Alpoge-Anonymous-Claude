module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart3
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private theorem sum_eq_lem_526 [Fintype ι] (a : Fin d → ι → ℂ) (x : ι → ℂ) (j : Fin d) :
    eval x (mvpolyPolyIdealDef_82 a j) = ∑ i, a j i * x i := by
  simp [mvpolyPolyIdealDef_82]

private theorem cont_eq_of_mvpoly_poly_lem_10 {σ : Type} (Q : MvPolynomial σ ℂ) :
    Continuous (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1360 {σ : Type} [Fintype σ] {n : WithTop ℕ∞} (Q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_398 {n : WithTop ℕ∞} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun w : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F w.1 w.2) := by
  have : (fun w : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F w.1 w.2) = fun w =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval w.1 (F.coeff k) * w.2 ^ k := by
    funext w
    simp [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact ContDiff.sum fun k _ => ((polynomial_rings_eq_of_mvpoly_poly_lem_1360 _).comp contDiff_fst).mul (contDiff_snd.pow k)

private theorem polynomial_rings_eq_of_diff_has_deriv_lem (φ : (Fin d → ℂ) × ℂ → ℂ) (z : (Fin d → ℂ) × ℂ)
    (hφ : DifferentiableAt ℂ φ z) {c : ℂ} (hc : HasDerivAt (fun y => φ (z.1, y)) c z.2)
    (hc0 : c ≠ 0) :
    ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) z := by
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ φ z)
  have h_eq_hyp_5348 : HasFDerivAt (fun w : (Fin d → ℂ) × ℂ => (w.1, φ w)) L z :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have matrix_linear_le_lem_662 : fderiv ℂ φ z (0, 1) = c := by
    have h1 : HasDerivAt (fun y : ℂ => ((z.1, y) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ))
        z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
    exact h2.unique hc
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have core_arithmetic_exists_lem_718 : fderiv ℂ φ z w = 0 := congrArg Prod.snd hw
    have hw' : w = w.2 • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp [hw1]
    rw [hw', map_smul, matrix_linear_le_lem_662, smul_eq_mul] at core_arithmetic_exists_lem_718
    have : w.2 = 0 := by
      rcases mul_eq_zero.1 core_arithmetic_exists_lem_718 with h | h
      · exact h
      · exact absurd h hc0
    rw [hw', this, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
    hinj).toContinuousLinearEquiv, ?_⟩
  convert h_eq_hyp_5348 using 1
  exact ContinuousLinearMap.ext fun w => rfl

private theorem mvpoly_poly_ideal_exists_lem_40 (𝒢 : PolynomialRingsNs2284 ι d) : Continuous 𝒢.combinatorics_graph_eq_of_finrank_lem :=
  continuous_pi fun j => cont_eq_of_mvpoly_poly_lem_10 (𝒢.coord j)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_144 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {𝒢 : PolynomialRingsNs2284 ι d} (h𝒢 : 𝒢.IsPresentation P h) {q : ι → ℂ}
    (hq : q ∈ zeroLocus ℂ P) (hD : eval (𝒢.combinatorics_graph_eq_of_finrank_lem q) 𝒢.matrix_linear_eq_lem_10600 ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ), IsOpen U ∧ 𝒢.combinatorics_graph_eq_of_finrank_lem q ∈ U ∧
      (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧ (∀ s ∈ U, ψ s ∈ zeroLocus ℂ P ∧ 𝒢.combinatorics_graph_eq_of_finrank_lem (ψ s) = s) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ q ∈ O ∧
        ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.combinatorics_graph_eq_of_finrank_lem x ∈ U ∧ ψ (𝒢.combinatorics_graph_eq_of_finrank_lem x) = x := by
  obtain ⟨-, -, -, -, -, hF, hG, witt_subspace_prop_of_mvpoly_poly_lem_138, hsep⟩ := h𝒢
  let φ : (Fin d → ℂ) × ℂ → ℂ := fun w => mvpolyPolyMvpolyDef_266 𝒢.eqn w.1 w.2
  let h_diff_hyp_18 : (Fin d → ℂ) × ℂ → ℂ := fun w => mvpolyPolyMvpolyDef_266 (Polynomial.derivative 𝒢.eqn) w.1 w.2
  have h_diff_hyp_44 : ContDiff ℂ 1 φ := polynomial_rings_eq_of_mvpoly_poly_lem_398 𝒢.eqn
  have h_cont_hyp_44 : Continuous h_diff_hyp_18 := (polynomial_rings_eq_of_mvpoly_poly_lem_398 (n := 0) _).continuous
  have hderiv : ∀ w : (Fin d → ℂ) × ℂ, HasDerivAt (fun y => φ (w.1, y)) (h_diff_hyp_18 w) w.2 := by
    intro w
    have := (𝒢.eqn.map (MvPolynomial.eval w.1)).hasDerivAt w.2
    simpa [φ, h_diff_hyp_18, mvpolyPolyMvpolyDef_266, Polynomial.derivative_map] using this
  have hequiv : ∀ w, h_diff_hyp_18 w ≠ 0 → ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) w :=
    fun w hw => polynomial_rings_eq_of_diff_has_deriv_lem φ w
      ((h_diff_hyp_44.differentiable one_ne_zero) w) (hderiv w) hw
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun w => (w.1, φ w)
  have hΦ : ContDiff ℂ 1 Φ := contDiff_fst.prodMk h_diff_hyp_44
  set z₀ : (Fin d → ℂ) × ℂ := (𝒢.combinatorics_graph_eq_of_finrank_lem q, eval q 𝒢.sep)
  have h_ne_zero_hyp_1970 : h_diff_hyp_18 z₀ ≠ 0 := by
    have hs := hsep _ hD
    have h0 : Polynomial.aeval (eval q 𝒢.sep) (𝒢.eqn.map (MvPolynomial.eval (𝒢.combinatorics_graph_eq_of_finrank_lem q))) = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hF q hq
    have := hs.aeval_derivative_ne_zero h0
    rw [Polynomial.coe_aeval_eq_eval] at this
    simpa [h_diff_hyp_18, mvpolyPolyMvpolyDef_266, z₀, Polynomial.derivative_map] using this
  obtain ⟨e₀, he₀⟩ := hequiv z₀ h_ne_zero_hyp_1970
  set R := (hΦ.contDiffAt (x := z₀)).toOpenPartialHomeomorph Φ he₀ one_ne_zero
  have h_eq_hyp_7250 : (R : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ) = Φ := rfl
  have hV : IsOpen (R.target ∩ R.symm ⁻¹' {w | h_diff_hyp_18 w ≠ 0}) :=
    R.continuousOn_symm.isOpen_inter_preimage R.open_target (isOpen_ne_fun h_cont_hyp_44 continuous_const)
  let U : Set (Fin d → ℂ) := ((fun s => ((s, 0) : (Fin d → ℂ) × ℂ)) ⁻¹'
    (R.target ∩ R.symm ⁻¹' {w | h_diff_hyp_18 w ≠ 0})) ∩ {s | eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0}
  have hUo : IsOpen U := (hV.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_ne_fun (cont_eq_of_mvpoly_poly_lem_10 _) continuous_const)
  let y : (Fin d → ℂ) → ℂ := fun s => (R.symm (s, 0)).2
  let ψ : (Fin d → ℂ) → ι → ℂ := fun s i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) s (y s) / eval s 𝒢.matrix_linear_eq_lem_10600
  have hRs : ∀ s ∈ U, R.symm (s, 0) = (s, y s) ∧ φ (s, y s) = 0 := by
    intro s hs
    have h1 := R.right_inv hs.1.1
    rw [h_eq_hyp_7250] at h1
    have ha : (R.symm (s, 0)).1 = s := congrArg Prod.fst h1
    have hb : φ (R.symm (s, 0)) = 0 := congrArg Prod.snd h1
    have he : R.symm (s, 0) = (s, y s) := Prod.ext ha rfl
    exact ⟨he, he ▸ hb⟩
  have h_mem_hyp_4284 : ∀ x ∈ zeroLocus ℂ P, ∀ s, 𝒢.combinatorics_graph_eq_of_finrank_lem x = s → eval x 𝒢.sep = y s →
      eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → ψ s = x := by
    intro x hx s hxs hxl hDs
    have hx' := (hG x hx (by rw [hxs]; exact hDs)).2
    funext i
    have hi := hx' i
    rw [hxs, hxl] at hi
    change mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) s (y s) / eval s 𝒢.matrix_linear_eq_lem_10600 = x i
    rw [div_eq_iff hDs, mul_comm]
    exact hi.symm
  let O : Set (ι → ℂ) := (fun x => (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep)) ⁻¹'
      (R.source ∩ ({w | h_diff_hyp_18 w ≠ 0} ∩ {w | eval w.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0}))
  have hOo : IsOpen O :=
    (R.open_source.inter ((isOpen_ne_fun h_cont_hyp_44 continuous_const).inter
      (isOpen_ne_fun ((cont_eq_of_mvpoly_poly_lem_10 _).comp continuous_fst) continuous_const))).preimage
      ((mvpoly_poly_ideal_exists_lem_40 𝒢).prodMk (cont_eq_of_mvpoly_poly_lem_10 _))
  have h_poly_hyp_98 : q ∈ O :=
    ⟨(hΦ.contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source he₀ one_ne_zero, h_ne_zero_hyp_1970, hD⟩
  have h_mem_hyp_3462 : ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.combinatorics_graph_eq_of_finrank_lem x ∈ U ∧ ψ (𝒢.combinatorics_graph_eq_of_finrank_lem x) = x := by
    rintro x ⟨h_step_hyp_58126, h_eq_hyp_5250, hxd, hxD⟩
    have mvpoly_poly_coeff_eq_lem_106 : R (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep) = (𝒢.combinatorics_graph_eq_of_finrank_lem x, 0) := by
      rw [h_eq_hyp_7250]
      exact Prod.ext rfl (hF x h_step_hyp_58126)
    have h_mem_hyp_44 : ((𝒢.combinatorics_graph_eq_of_finrank_lem x, 0) : (Fin d → ℂ) × ℂ) ∈ R.target := mvpoly_poly_coeff_eq_lem_106 ▸ R.map_source h_eq_hyp_5250
    have hinv : R.symm (𝒢.combinatorics_graph_eq_of_finrank_lem x, 0) = (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep) := by
      rw [← mvpoly_poly_coeff_eq_lem_106]; exact R.left_inv h_eq_hyp_5250
    have hmem : 𝒢.combinatorics_graph_eq_of_finrank_lem x ∈ U := ⟨⟨h_mem_hyp_44, by
      change h_diff_hyp_18 (R.symm (𝒢.combinatorics_graph_eq_of_finrank_lem x, 0)) ≠ 0
      rw [hinv]; exact hxd⟩, hxD⟩
    refine ⟨hmem, h_mem_hyp_4284 x h_step_hyp_58126 _ rfl ?_ hxD⟩
    change eval x 𝒢.sep = (R.symm (𝒢.combinatorics_graph_eq_of_finrank_lem x, 0)).2
    rw [hinv]
  refine ⟨U, ψ, hUo, (h_mem_hyp_3462 q ⟨hq, h_poly_hyp_98⟩).1, ?_, ?_, O, hOo, h_poly_hyp_98, h_mem_hyp_3462⟩
  · intro s hs
    have hy : ContDiffAt ℂ 1 y s := by
      obtain ⟨e, he⟩ := hequiv (R.symm (s, 0)) hs.1.2
      have hsymm : ContDiffAt ℂ 1 R.symm (s, 0) :=
        R.contDiffAt_symm hs.1.1 he hΦ.contDiffAt
      exact contDiffAt_snd.comp s (hsymm.comp s (contDiffAt_id.prodMk contDiffAt_const))
    have h_step_hyp_18170 : ContDiffAt ℂ 1 (fun s => (s, y s)) s := contDiffAt_id.prodMk hy
    refine contDiffAt_pi.2 fun i => ?_
    exact (((polynomial_rings_eq_of_mvpoly_poly_lem_398 (𝒢.coreArithmeticDef_472 i)).contDiffAt).comp s h_step_hyp_18170).div
      (polynomial_rings_eq_of_mvpoly_poly_lem_1360 _).contDiffAt hs.2
  · intro s hs
    obtain ⟨-, h_ne_zero_hyp_34⟩ := hRs s hs
    obtain ⟨x, h_step_hyp_58126, hxc, hxl⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 s (y s) hs.2 h_ne_zero_hyp_34
    have := h_mem_hyp_4284 x h_step_hyp_58126 s hxc hxl hs.2
    rw [this]
    exact ⟨h_step_hyp_58126, hxc⟩


private theorem polynomial_rings_prop_of_mvpoly_poly_lem_622 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (a : Fin d → ι → ℂ) (t : (ι → ℂ) → Fin d → ℂ) (ψ : (Fin d → ℂ) → ι → ℂ) {q : ι → ℂ}
    {O : Set (ι → ℂ)} (ht : ContinuousAt t q) (hO : O ∈ nhds q)
    (h_mem_hyp_22 : ∀ x ∈ zeroLocus ℂ P ∩ O, ψ (t x) = x) (hψ : ContDiffAt ℂ 1 ψ (t q))
    (hinj : Function.Injective
      (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ (t q) u i)) :
    IsMvpolyPolyPropPred56 P (mvpolyPolyIdealDef_82 a) q := by
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ i, a j i • ContinuousLinearMap.proj i
  have hL : ∀ v j, L v j = ∑ i, a j i * v i := by
    intro v j
    simp [L, smul_eq_mul]
  set f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := L.comp (fderiv ℂ ψ (t q))
  have h_inj_hyp_14 : Function.Injective f' := by
    intro u v huv
    apply hinj
    funext j
    have := congrFun huv j
    simpa [f', hL] using this
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (f' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
      h_inj_hyp_14).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = f' := by
    ext u : 1
    rfl
  have hstrict :
      HasStrictFDerivAt (fun s => L (ψ s)) (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t q) := by
    rw [he]
    exact L.hasStrictFDerivAt.comp (t q) (hψ.hasStrictFDerivAt one_ne_zero)
  set W := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).source with hW
  have h_mem_hyp_204 : W ∈ nhds (t q) :=
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have h_step_hyp_63254 : Set.InjOn (fun s => L (ψ s)) W := by
    have := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).injOn
    simpa [hstrict.toOpenPartialHomeomorph_coe] using this
  refine ⟨O ∩ t ⁻¹' W, Filter.inter_mem hO (ht.preimage_mem_nhds h_mem_hyp_204), ?_⟩
  rintro x ⟨hxP, h_eq_hyp_5250, hxW⟩ y ⟨h_step_hyp_56252, h_mem_hyp_2612, h_step_hyp_4652⟩ hxy
  have hx : ψ (t x) = x := h_mem_hyp_22 x ⟨hxP, h_eq_hyp_5250⟩
  have hy : ψ (t y) = y := h_mem_hyp_22 y ⟨h_step_hyp_56252, h_mem_hyp_2612⟩
  have h_step_hyp_56326 : L (ψ (t x)) = L (ψ (t y)) := by
    rw [hx, hy]
    funext j
    have := congrFun hxy j
    simp only [sum_eq_lem_526] at this
    simpa [hL] using this
  have h_step_hyp_12750 : t x = t y := h_step_hyp_63254 hxW h_step_hyp_4652 h_step_hyp_56326
  rw [← hx, ← hy, h_step_hyp_12750]


private def polynomialRingsDef_1024 [Fintype ι] [DecidableEq ι] (ψ : (Fin d → ℂ) → ι → ℂ) (p : ι → ℂ)
    (i₀ : ι) (c : Fin d → ι → ℂ) : Fin d → ι → ℂ :=
  fun j i => if i = i₀ then
    -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (fun k => c k i₀) i' - p i')) /
      (ψ (fun k => c k i₀) i₀ - p i₀)
  else c j i

private theorem diff_prop_lem_8 [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (coeff_ne_zero_of_val_lem : ψ (fun k => c k i₀) i₀ ≠ p i₀) :
    DifferentiableAt ℂ (polynomialRingsDef_1024 ψ p i₀) c := by
  have hcol : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => fun k => c k i₀) c := by fun_prop
  have h_step_hyp_23174 : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀)) c :=
    hψ.comp c hcol
  have hcomp : ∀ i', DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀) i') c :=
    fun i' => differentiableAt_pi.1 h_step_hyp_23174 i'
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = i₀
  · subst hi
    simp only [polynomialRingsDef_1024, ↓reduceIte, div_eq_mul_inv]
    have hden : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => ψ (fun k => x k i) i - p i) c :=
      (hcomp i).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun x : Fin d → ι → ℂ => (ψ (fun k => x k i) i - p i)⁻¹) c :=
      (hasDerivAt_inv (sub_ne_zero.2 coeff_ne_zero_of_val_lem)).differentiableAt.comp c hden
    refine DifferentiableAt.mul ?_ hinv
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum fun i' _ => ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => x j i') c).mul
      ((hcomp i').sub_const _)
  · simp only [polynomialRingsDef_1024, hi, ↓reduceIte]
    fun_prop

private theorem deriv_eq_zero_of_diff_lem_6 [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ} {u : Fin d → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (coeff_ne_zero_of_val_lem : ψ (fun k => c k i₀) i₀ ≠ p i₀)
    (det_exists_lem_30 : ∀ j, ∑ i, polynomialRingsDef_1024 ψ p i₀ c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0) :
    fderiv ℂ (polynomialRingsDef_1024 ψ p i₀) c (fun j i => if i = i₀ then u j else 0) = 0 := by
  set s : Fin d → ℂ := fun k => c k i₀ with hs
  set e : Fin d → ι → ℂ := fun j i => if i = i₀ then u j else 0 with he
  set v := fderiv ℂ ψ s u with core_arithmetic_eq_lem_15176
  have h_step_hyp_45128 : HasDerivAt (fun ε : ℂ => c + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add c
  have h1 : HasDerivAt (fun ε : ℂ => polynomialRingsDef_1024 ψ p i₀ (c + ε • e))
      (fderiv ℂ (polynomialRingsDef_1024 ψ p i₀) c e) 0 :=
    (diff_prop_lem_8 hψ coeff_ne_zero_of_val_lem).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_hyp_45128
      (by simp)
  have polynomial_rings_eq_lem_5442 : HasDerivAt (fun ε : ℂ => s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add s
  have hγ : HasDerivAt (fun ε : ℂ => ψ (s + ε • u)) v 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) polynomial_rings_eq_lem_5442 (by simp)
  have h_eq_hyp_1808 : ∀ i', HasDerivAt (fun ε : ℂ => ψ (s + ε • u) i') (v i') 0 :=
    fun i' => hasDerivAt_pi.1 hγ i'
  have h_step_hyp_40100 : ∀ ε : ℂ, (fun k => (c + ε • e) k i₀) = s + ε • u := by
    intro ε; funext k; simp [he, hs]
  have h_eq_hyp_9734 : (fun ε : ℂ => polynomialRingsDef_1024 ψ p i₀ (c + ε • e)) = fun ε j i =>
      if i = i₀ then -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (s + ε • u) i' - p i')) /
        (ψ (s + ε • u) i₀ - p i₀) else c j i := by
    funext ε j i
    simp only [polynomialRingsDef_1024, h_step_hyp_40100]
    split_ifs with hi
    · congr 2
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have : i' ≠ i₀ := Finset.ne_of_mem_erase hi'
      simp [he, this]
    · simp [he, hi]
  have h2 : HasDerivAt (fun ε : ℂ => polynomialRingsDef_1024 ψ p i₀ (c + ε • e)) 0 0 := by
    rw [h_eq_hyp_9734, hasDerivAt_pi]
    intro j
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Pi.zero_apply]
      have hM : ψ (s + (0 : ℂ) • u) i - p i ≠ 0 := by simpa using sub_ne_zero.2 coeff_ne_zero_of_val_lem
      have hN := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun i' _ =>
        ((h_eq_hyp_1808 i').sub_const (p i')).const_mul (c j i')
      have hD := (hN.neg.div ((h_eq_hyp_1808 i).sub_const (p i)) hM)
      convert hD using 1
      simp only [Pi.neg_apply, zero_smul, add_zero]
      have hk := det_exists_lem_30 j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      have h_prod_mem_hyp_4 : ∑ x ∈ Finset.univ.erase i, polynomialRingsDef_1024 ψ p i c j x * v x =
          ∑ x ∈ Finset.univ.erase i, c j x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [polynomialRingsDef_1024, Finset.ne_of_mem_erase hx]
      rw [h_prod_mem_hyp_4] at hk
      simp only [polynomialRingsDef_1024, ↓reduceIte] at hk
      simp only [← hs] at hk
      have hM' : ψ s i - p i ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
      have core_arithmetic_eq_lem_1694 : (∑ x ∈ Finset.univ.erase i, c j x * v x) * (ψ s i - p i) -
          (∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x)) * v i = 0 := by
        field_simp at hk
        linear_combination hk
      rw [eq_comm, div_eq_zero_iff]
      left
      linear_combination -core_arithmetic_eq_lem_1694
    · simp only [hi, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

private theorem deriv_inj_exists_of_diff_lem [Fintype ι] (U : Set (Fin d → ℂ))
    (ψ : (Fin d → ℂ) → ι → ℂ) (hψ : ∀ s ∈ U, DifferentiableAt ℂ ψ s) (p : ι → ℂ) (i₀ : ι) :
    volume {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} = 0 := by
  classical
  set IsSubmoduleMatrixMatrixIffPred := polynomialRingsDef_1024 ψ p i₀ with h_exists_hyp_20
  let S : Set (Fin d → ι → ℂ) := {c | (fun k => c k i₀) ∈ U ∧ ψ (fun k => c k i₀) i₀ ≠ p i₀ ∧
    ∃ u : Fin d → ℂ, u ≠ 0 ∧
      ∀ j, ∑ i, IsSubmoduleMatrixMatrixIffPred c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0}
  have hsub : {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} ⊆ IsSubmoduleMatrixMatrixIffPred '' S := by
    rintro a ⟨s, hsU, coeff_ne_zero_of_val_lem, h_step_hyp_26934, hinj⟩
    set c : Fin d → ι → ℂ := fun j i => if i = i₀ then s j else a j i with hc
    have hcol : (fun k => c k i₀) = s := by funext k; simp [hc]
    have hca : IsSubmoduleMatrixMatrixIffPred c = a := by
      funext j i
      by_cases hi : i = i₀
      · subst hi
        simp only [h_exists_hyp_20, polynomialRingsDef_1024, ↓reduceIte, hcol]
        have h_prod_mem_hyp_4 : ∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x) =
            ∑ x ∈ Finset.univ.erase i, a j x * (ψ s x - p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hc, Finset.ne_of_mem_erase hx]
        rw [h_prod_mem_hyp_4]
        have h0 : ∑ x, a j x * (ψ s x - p x) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, h_step_hyp_26934 j, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
        have hM : ψ s i - p i ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
        rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff hM]
        linear_combination h0
      · simp [h_exists_hyp_20, polynomialRingsDef_1024, hi, hc]
    refine ⟨c, ⟨by rw [hcol]; exact hsU, by rw [hcol]; exact coeff_ne_zero_of_val_lem, ?_⟩, hca⟩
    rw [hcol, hca]
    obtain ⟨u₁, tensorLiouvilleDef_56, h12, h_ne_hyp_434⟩ : ∃ u₁ tensorLiouvilleDef_56 : Fin d → ℂ, (fun j => ∑ i, a j i *
        fderiv ℂ ψ s u₁ i) = (fun j => ∑ i, a j i * fderiv ℂ ψ s tensorLiouvilleDef_56 i) ∧ u₁ ≠ tensorLiouvilleDef_56 := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u₁, tensorLiouvilleDef_56, h, coeff_ne_zero_of_val_lem⟩ := hinj
      exact ⟨u₁, tensorLiouvilleDef_56, h, coeff_ne_zero_of_val_lem⟩
    refine ⟨u₁ - tensorLiouvilleDef_56, sub_ne_zero.2 h_ne_hyp_434, fun j => ?_⟩
    have := congrFun h12 j
    simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  refine measure_mono_null hsub ?_
  have : (volume : Measure (Fin d → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (ι → ℂ)))
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun c => (fderiv ℂ IsSubmoduleMatrixMatrixIffPred c).restrictScalars ℝ) (fun c hc => ?_) (fun c hc => ?_)
  · exact ((diff_prop_lem_8 (hψ _ hc.1) hc.2.1).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  · obtain ⟨hcU, coeff_ne_zero_of_val_lem, u, hu, det_exists_lem_30⟩ := hc
    have witt_subspace_eq_zero_lem_174 := deriv_eq_zero_of_diff_lem_6 (hψ _ hcU) coeff_ne_zero_of_val_lem det_exists_lem_30
    by_contra diff_det_eq_of_matrix_lem_6
    have hunit : IsUnit ((fderiv ℂ IsSubmoduleMatrixMatrixIffPred c).restrictScalars ℝ : (Fin d → ι → ℂ) →ₗ[ℝ]
        (Fin d → ι → ℂ)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
    have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
    have he : (fun j i => if i = i₀ then u j else 0 : Fin d → ι → ℂ) ≠ 0 := by
      intro h0
      apply hu
      funext k
      simpa using congrFun (congrFun h0 k) i₀
    apply he
    apply hinj
    simpa using witt_subspace_eq_zero_lem_174


theorem abs_eq_lem_844 : MvpolyPolyIdealStruct136 := by
  intro ι _ P h d 𝒢 _ h𝒢 p
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Filter.Eventually.of_forall fun a q _ hqp => absurd (Subsingleton.elim q p) hqp
  set G : Set (ι → ℂ) := {q | q ∈ zeroLocus ℂ P ∧ q ≠ p ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem q) 𝒢.matrix_linear_eq_lem_10600 ≠ 0}
    with hG
  have h_step_hyp_260 : ∀ q₀ ∈ G, ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ)
      (O : Set (ι → ℂ)) (i₀ : ι), IsOpen O ∧ q₀ ∈ O ∧ (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧
        (∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.combinatorics_graph_eq_of_finrank_lem x ∈ U ∧ ψ (𝒢.combinatorics_graph_eq_of_finrank_lem x) = x) ∧
        ∀ x ∈ O, x i₀ ≠ p i₀ := by
    rintro q₀ ⟨hqX, hqp, h_le_hyp_12776⟩
    obtain ⟨U, ψ, -, -, hψ, -, O, hO, h_poly_hyp_98, h_mvpoly_poly_eq_hyp_16⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_144 h𝒢 hqX h_le_hyp_12776
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, q₀ i₀ ≠ p i₀ := by
      by_contra hc
      push Not at hc
      exact hqp (funext hc)
    refine ⟨U, ψ, O ∩ {x | x i₀ ≠ p i₀}, i₀,
      hO.inter (isOpen_ne_fun (continuous_apply i₀) continuous_const), ⟨h_poly_hyp_98, hi₀⟩, hψ,
      fun x hx => h_mvpoly_poly_eq_hyp_16 x ⟨hx.1, hx.2.1⟩, fun x hx => hx.2⟩
  choose! U ψ O i₀ hO h_poly_hyp_98 hψ h_mvpoly_poly_eq_hyp_16 hi₀ using h_step_hyp_260
  obtain ⟨T, h_step_hyp_47444, h_mem_hyp_1064, h_step_hyp_14776⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := O)
    fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (h_poly_hyp_98 q hq))
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff h_mem_hyp_1064).2 fun q₀ hq₀ =>
    deriv_inj_exists_of_diff_lem (U q₀) (ψ q₀)
      (fun s hs => (hψ q₀ (h_step_hyp_47444 hq₀) s hs).differentiableAt one_ne_zero) p (i₀ q₀))
  intro a ha
  simp only [Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨q, h_eq_hyp_6618, hqp, h_le_hyp_12776, hni⟩ := ha
  have h_mem_hyp_362 : q ∈ G := ⟨h_eq_hyp_6618.1, hqp, h_le_hyp_12776⟩
  obtain ⟨q₀, h_le_hyp_7478, h_step_hyp_30902⟩ := Set.mem_iUnion₂.1 (h_step_hyp_14776 h_mem_hyp_362)
  have h_eq_hyp_2786 := h_step_hyp_47444 h_le_hyp_7478
  obtain ⟨htU, h_step_hyp_13780⟩ := h_mvpoly_poly_eq_hyp_16 q₀ h_eq_hyp_2786 q ⟨h_eq_hyp_6618.1, h_step_hyp_30902⟩
  refine Set.mem_iUnion₂.2 ⟨q₀, h_le_hyp_7478, 𝒢.combinatorics_graph_eq_of_finrank_lem q, htU, ?_, ?_, ?_⟩
  · rw [h_step_hyp_13780]
    exact hi₀ q₀ h_eq_hyp_2786 q h_step_hyp_30902
  · intro j
    rw [h_step_hyp_13780]
    have := h_eq_hyp_6618.2 j
    simp only [sum_eq_lem_526] at this
    exact this
  · intro hinj
    exact hni (polynomial_rings_prop_of_mvpoly_poly_lem_622 a 𝒢.combinatorics_graph_eq_of_finrank_lem (ψ q₀) (mvpoly_poly_ideal_exists_lem_40 𝒢).continuousAt
      ((hO q₀ h_eq_hyp_2786).mem_nhds h_step_hyp_30902) (fun x hx => (h_mvpoly_poly_eq_hyp_16 q₀ h_eq_hyp_2786 x hx).2) (hψ q₀ h_eq_hyp_2786 _ htU) hinj)

end Arithmetic2.AbelianHeights
