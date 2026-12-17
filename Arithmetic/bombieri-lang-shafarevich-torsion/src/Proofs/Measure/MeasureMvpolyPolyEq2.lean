module
public import Proofs.Measure.MeasureMvpolyPoly7
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private theorem eval_eq_of_complex_lem_4 [Fintype ι] (a : Fin d → ι → ℂ) (x : ι → ℂ) (j : Fin d) :
    eval x (mvpolyComplexSumDef a j) = ∑ i, a j i * x i := by
  simp [mvpolyComplexSumDef]

private theorem complex_continuous_of_mvpoly_lem_2 {σ : Type} (Q : MvPolynomial σ ℂ) :
    Continuous (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

private theorem complex_eval_of_mvpoly_lem_15 {σ : Type} [Fintype σ] {n : WithTop ℕ∞} (Q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem complex_of_mvpoly_poly_lem_4 {n : WithTop ℕ∞} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun w : (Fin d → ℂ) × ℂ => auxDef_8561 F w.1 w.2) := by
  have : (fun w : (Fin d → ℂ) × ℂ => auxDef_8561 F w.1 w.2) = fun w =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval w.1 (F.coeff k) * w.2 ^ k := by
    funext w
    simp [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact ContDiff.sum fun k _ => ((complex_eval_of_mvpoly_lem_15 _).comp contDiff_fst).mul (contDiff_snd.pow k)

private theorem complex_deriv_exists_lem_2 (φ : (Fin d → ℂ) × ℂ → ℂ) (z : (Fin d → ℂ) × ℂ)
    (hφ : DifferentiableAt ℂ φ z) {c : ℂ} (hc : HasDerivAt (fun y => φ (z.1, y)) c z.2)
    (hc0 : c ≠ 0) :
    ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) z := by
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ φ z)
  have h_step_30822 : HasFDerivAt (fun w : (Fin d → ℂ) × ℂ => (w.1, φ w)) L z :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have aux_sym_3145 : fderiv ℂ φ z (0, 1) = c := by
    have h1 : HasDerivAt (fun y : ℂ => ((z.1, y) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ))
        z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
    exact h2.unique hc
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have aux_sym_5848 : fderiv ℂ φ z w = 0 := congrArg Prod.snd hw
    have hw' : w = w.2 • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp [hw1]
    rw [hw', map_smul, aux_sym_3145, smul_eq_mul] at aux_sym_5848
    have : w.2 = 0 := by
      rcases mul_eq_zero.1 aux_sym_5848 with h | h
      · exact h
      · exact absurd h hc0
    rw [hw', this, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
    hinj).toContinuousLinearEquiv, ?_⟩
  convert h_step_30822 using 1
  exact ContinuousLinearMap.ext fun w => rfl

private theorem continuous_lem_219 (𝒢 : AuxNs6719 ι d) : Continuous 𝒢.aux_sym_313 :=
  continuous_pi fun j => complex_continuous_of_mvpoly_lem_2 (𝒢.coord j)

private theorem complex_eq_of_mvpoly_ideal_lem [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {𝒢 : AuxNs6719 ι d} (h𝒢 : 𝒢.aux_decl_163 P h) {q : ι → ℂ}
    (hq : q ∈ zeroLocus ℂ P) (hD : eval (𝒢.aux_sym_313 q) 𝒢.aux_sym_8326 ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ), IsOpen U ∧ 𝒢.aux_sym_313 q ∈ U ∧
      (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧ (∀ s ∈ U, ψ s ∈ zeroLocus ℂ P ∧ 𝒢.aux_sym_313 (ψ s) = s) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ q ∈ O ∧
        ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.aux_sym_313 x ∈ U ∧ ψ (𝒢.aux_sym_313 x) = x := by
  obtain ⟨-, -, -, -, -, hF, hG, aux_sym_5102, hsep⟩ := h𝒢
  let φ : (Fin d → ℂ) × ℂ → ℂ := fun w => auxDef_8561 𝒢.eqn w.1 w.2
  let h_step_7180 : (Fin d → ℂ) × ℂ → ℂ := fun w => auxDef_8561 (Polynomial.derivative 𝒢.eqn) w.1 w.2
  have h_step_20666 : ContDiff ℂ 1 φ := complex_of_mvpoly_poly_lem_4 𝒢.eqn
  have h_step_8251 : Continuous h_step_7180 := (complex_of_mvpoly_poly_lem_4 (n := 0) _).continuous
  have hderiv : ∀ w : (Fin d → ℂ) × ℂ, HasDerivAt (fun y => φ (w.1, y)) (h_step_7180 w) w.2 := by
    intro w
    have := (𝒢.eqn.map (MvPolynomial.eval w.1)).hasDerivAt w.2
    simpa [φ, h_step_7180, auxDef_8561, Polynomial.derivative_map] using this
  have hequiv : ∀ w, h_step_7180 w ≠ 0 → ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) w :=
    fun w hw => complex_deriv_exists_lem_2 φ w
      ((h_step_20666.differentiable one_ne_zero) w) (hderiv w) hw
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun w => (w.1, φ w)
  have hΦ : ContDiff ℂ 1 Φ := contDiff_fst.prodMk h_step_20666
  set z₀ : (Fin d → ℂ) × ℂ := (𝒢.aux_sym_313 q, eval q 𝒢.sep)
  have h_step_52991 : h_step_7180 z₀ ≠ 0 := by
    have hs := hsep _ hD
    have h0 : Polynomial.aeval (eval q 𝒢.sep) (𝒢.eqn.map (MvPolynomial.eval (𝒢.aux_sym_313 q))) = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hF q hq
    have := hs.aeval_derivative_ne_zero h0
    rw [Polynomial.coe_aeval_eq_eval] at this
    simpa [h_step_7180, auxDef_8561, z₀, Polynomial.derivative_map] using this
  obtain ⟨e₀, he₀⟩ := hequiv z₀ h_step_52991
  set R := (hΦ.contDiffAt (x := z₀)).toOpenPartialHomeomorph Φ he₀ one_ne_zero
  have h_step_41580 : (R : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ) = Φ := rfl
  have hV : IsOpen (R.target ∩ R.symm ⁻¹' {w | h_step_7180 w ≠ 0}) :=
    R.continuousOn_symm.isOpen_inter_preimage R.open_target (isOpen_ne_fun h_step_8251 continuous_const)
  let U : Set (Fin d → ℂ) := ((fun s => ((s, 0) : (Fin d → ℂ) × ℂ)) ⁻¹'
    (R.target ∩ R.symm ⁻¹' {w | h_step_7180 w ≠ 0})) ∩ {s | eval s 𝒢.aux_sym_8326 ≠ 0}
  have hUo : IsOpen U := (hV.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_ne_fun (complex_continuous_of_mvpoly_lem_2 _) continuous_const)
  let y : (Fin d → ℂ) → ℂ := fun s => (R.symm (s, 0)).2
  let ψ : (Fin d → ℂ) → ι → ℂ := fun s i => auxDef_8561 (𝒢.aux_sym_1845 i) s (y s) / eval s 𝒢.aux_sym_8326
  have hRs : ∀ s ∈ U, R.symm (s, 0) = (s, y s) ∧ φ (s, y s) = 0 := by
    intro s hs
    have h1 := R.right_inv hs.1.1
    rw [h_step_41580] at h1
    have ha : (R.symm (s, 0)).1 = s := congrArg Prod.fst h1
    have hb : φ (R.symm (s, 0)) = 0 := congrArg Prod.snd h1
    have he : R.symm (s, 0) = (s, y s) := Prod.ext ha rfl
    exact ⟨he, he ▸ hb⟩
  have h_step_55102 : ∀ x ∈ zeroLocus ℂ P, ∀ s, 𝒢.aux_sym_313 x = s → eval x 𝒢.sep = y s →
      eval s 𝒢.aux_sym_8326 ≠ 0 → ψ s = x := by
    intro x hx s hxs hxl hDs
    have hx' := (hG x hx (by rw [hxs]; exact hDs)).2
    funext i
    have hi := hx' i
    rw [hxs, hxl] at hi
    change auxDef_8561 (𝒢.aux_sym_1845 i) s (y s) / eval s 𝒢.aux_sym_8326 = x i
    rw [div_eq_iff hDs, mul_comm]
    exact hi.symm
  let O : Set (ι → ℂ) := (fun x => (𝒢.aux_sym_313 x, eval x 𝒢.sep)) ⁻¹'
      (R.source ∩ ({w | h_step_7180 w ≠ 0} ∩ {w | eval w.1 𝒢.aux_sym_8326 ≠ 0}))
  have hOo : IsOpen O :=
    (R.open_source.inter ((isOpen_ne_fun h_step_8251 continuous_const).inter
      (isOpen_ne_fun ((complex_continuous_of_mvpoly_lem_2 _).comp continuous_fst) continuous_const))).preimage
      ((continuous_lem_219 𝒢).prodMk (complex_continuous_of_mvpoly_lem_2 _))
  have h_step_54392 : q ∈ O :=
    ⟨(hΦ.contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source he₀ one_ne_zero, h_step_52991, hD⟩
  have h_step_44878 : ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.aux_sym_313 x ∈ U ∧ ψ (𝒢.aux_sym_313 x) = x := by
    rintro x ⟨h_step_51427, h_step_30374, hxd, hxD⟩
    have aux_sym_5060 : R (𝒢.aux_sym_313 x, eval x 𝒢.sep) = (𝒢.aux_sym_313 x, 0) := by
      rw [h_step_41580]
      exact Prod.ext rfl (hF x h_step_51427)
    have h_step_431 : ((𝒢.aux_sym_313 x, 0) : (Fin d → ℂ) × ℂ) ∈ R.target := aux_sym_5060 ▸ R.map_source h_step_30374
    have hinv : R.symm (𝒢.aux_sym_313 x, 0) = (𝒢.aux_sym_313 x, eval x 𝒢.sep) := by
      rw [← aux_sym_5060]; exact R.left_inv h_step_30374
    have hmem : 𝒢.aux_sym_313 x ∈ U := ⟨⟨h_step_431, by
      change h_step_7180 (R.symm (𝒢.aux_sym_313 x, 0)) ≠ 0
      rw [hinv]; exact hxd⟩, hxD⟩
    refine ⟨hmem, h_step_55102 x h_step_51427 _ rfl ?_ hxD⟩
    change eval x 𝒢.sep = (R.symm (𝒢.aux_sym_313 x, 0)).2
    rw [hinv]
  refine ⟨U, ψ, hUo, (h_step_44878 q ⟨hq, h_step_54392⟩).1, ?_, ?_, O, hOo, h_step_54392, h_step_44878⟩
  · intro s hs
    have hy : ContDiffAt ℂ 1 y s := by
      obtain ⟨e, he⟩ := hequiv (R.symm (s, 0)) hs.1.2
      have hsymm : ContDiffAt ℂ 1 R.symm (s, 0) :=
        R.contDiffAt_symm hs.1.1 he hΦ.contDiffAt
      exact contDiffAt_snd.comp s (hsymm.comp s (contDiffAt_id.prodMk contDiffAt_const))
    have h_step_16059 : ContDiffAt ℂ 1 (fun s => (s, y s)) s := contDiffAt_id.prodMk hy
    refine contDiffAt_pi.2 fun i => ?_
    exact (((complex_of_mvpoly_poly_lem_4 (𝒢.aux_sym_1845 i)).contDiffAt).comp s h_step_16059).div
      (complex_eval_of_mvpoly_lem_15 _).contDiffAt hs.2
  · intro s hs
    obtain ⟨-, h_step_1004⟩ := hRs s hs
    obtain ⟨x, h_step_51427, hxc, hxl⟩ := aux_sym_5102 s (y s) hs.2 h_step_1004
    have := h_step_55102 x h_step_51427 s hxc hxl hs.2
    rw [this]
    exact ⟨h_step_51427, hxc⟩


private theorem of_mvpoly_ideal_lem_29 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (a : Fin d → ι → ℂ) (t : (ι → ℂ) → Fin d → ℂ) (ψ : (Fin d → ℂ) → ι → ℂ) {q : ι → ℂ}
    {O : Set (ι → ℂ)} (ht : ContinuousAt t q) (hO : O ∈ nhds q)
    (h_step_331 : ∀ x ∈ zeroLocus ℂ P ∩ O, ψ (t x) = x) (hψ : ContDiffAt ℂ 1 ψ (t q))
    (hinj : Function.Injective
      (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ (t q) u i)) :
    mvpolyIdealComplexDef_14 P (mvpolyComplexSumDef a) q := by
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ i, a j i • ContinuousLinearMap.proj i
  have hL : ∀ v j, L v j = ∑ i, a j i * v i := by
    intro v j
    simp [L, smul_eq_mul]
  set f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := L.comp (fderiv ℂ ψ (t q))
  have h_step_3294 : Function.Injective f' := by
    intro u v huv
    apply hinj
    funext j
    have := congrFun huv j
    simpa [f', hL] using this
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (f' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
      h_step_3294).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = f' := by
    ext u : 1
    rfl
  have hstrict :
      HasStrictFDerivAt (fun s => L (ψ s)) (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t q) := by
    rw [he]
    exact L.hasStrictFDerivAt.comp (t q) (hψ.hasStrictFDerivAt one_ne_zero)
  set W := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).source with hW
  have h_step_2295 : W ∈ nhds (t q) :=
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have h_step_56021 : Set.InjOn (fun s => L (ψ s)) W := by
    have := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).injOn
    simpa [hstrict.toOpenPartialHomeomorph_coe] using this
  refine ⟨O ∩ t ⁻¹' W, Filter.inter_mem hO (ht.preimage_mem_nhds h_step_2295), ?_⟩
  rintro x ⟨hxP, h_step_30374, hxW⟩ y ⟨h_step_49800, h_step_33697, h_step_4077⟩ hxy
  have hx : ψ (t x) = x := h_step_331 x ⟨hxP, h_step_30374⟩
  have hy : ψ (t y) = y := h_step_331 y ⟨h_step_49800, h_step_33697⟩
  have h_step_49852 : L (ψ (t x)) = L (ψ (t y)) := by
    rw [hx, hy]
    funext j
    have := congrFun hxy j
    simp only [eval_eq_of_complex_lem_4] at this
    simpa [hL] using this
  have h_step_11268 : t x = t y := h_step_56021 hxW h_step_4077 h_step_49852
  rw [← hx, ← hy, h_step_11268]


private def complexFinsetSumDef_9 [Fintype ι] [DecidableEq ι] (ψ : (Fin d → ℂ) → ι → ℂ) (p : ι → ℂ)
    (i₀ : ι) (c : Fin d → ι → ℂ) : Fin d → ι → ℂ :=
  fun j i => if i = i₀ then
    -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (fun k => c k i₀) i' - p i')) /
      (ψ (fun k => c k i₀) i₀ - p i₀)
  else c j i

private theorem complex_deriv_lem_31 [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (aux_sym_8036 : ψ (fun k => c k i₀) i₀ ≠ p i₀) :
    DifferentiableAt ℂ (complexFinsetSumDef_9 ψ p i₀) c := by
  have hcol : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => fun k => c k i₀) c := by fun_prop
  have h_step_20513 : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀)) c :=
    hψ.comp c hcol
  have hcomp : ∀ i', DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀) i') c :=
    fun i' => differentiableAt_pi.1 h_step_20513 i'
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = i₀
  · subst hi
    simp only [complexFinsetSumDef_9, ↓reduceIte, div_eq_mul_inv]
    have hden : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => ψ (fun k => x k i) i - p i) c :=
      (hcomp i).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun x : Fin d → ι → ℂ => (ψ (fun k => x k i) i - p i)⁻¹) c :=
      (hasDerivAt_inv (sub_ne_zero.2 aux_sym_8036)).differentiableAt.comp c hden
    refine DifferentiableAt.mul ?_ hinv
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum fun i' _ => ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => x j i') c).mul
      ((hcomp i').sub_const _)
  · simp only [complexFinsetSumDef_9, hi, ↓reduceIte]
    fun_prop

private theorem complex_deriv_eq_zero_of_sum_lem [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ} {u : Fin d → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (aux_sym_8036 : ψ (fun k => c k i₀) i₀ ≠ p i₀)
    (aux_sym_5181 : ∀ j, ∑ i, complexFinsetSumDef_9 ψ p i₀ c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0) :
    fderiv ℂ (complexFinsetSumDef_9 ψ p i₀) c (fun j i => if i = i₀ then u j else 0) = 0 := by
  set s : Fin d → ℂ := fun k => c k i₀ with hs
  set e : Fin d → ι → ℂ := fun j i => if i = i₀ then u j else 0 with he
  set v := fderiv ℂ ψ s u with aux_sym_6589
  have h_step_39849 : HasDerivAt (fun ε : ℂ => c + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add c
  have h1 : HasDerivAt (fun ε : ℂ => complexFinsetSumDef_9 ψ p i₀ (c + ε • e))
      (fderiv ℂ (complexFinsetSumDef_9 ψ p i₀) c e) 0 :=
    (complex_deriv_lem_31 hψ aux_sym_8036).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_step_39849
      (by simp)
  have aux_sym_8119 : HasDerivAt (fun ε : ℂ => s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add s
  have hγ : HasDerivAt (fun ε : ℂ => ψ (s + ε • u)) v 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) aux_sym_8119 (by simp)
  have h_step_10321 : ∀ i', HasDerivAt (fun ε : ℂ => ψ (s + ε • u) i') (v i') 0 :=
    fun i' => hasDerivAt_pi.1 hγ i'
  have h_step_35384 : ∀ ε : ℂ, (fun k => (c + ε • e) k i₀) = s + ε • u := by
    intro ε; funext k; simp [he, hs]
  have h_step_55675 : (fun ε : ℂ => complexFinsetSumDef_9 ψ p i₀ (c + ε • e)) = fun ε j i =>
      if i = i₀ then -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (s + ε • u) i' - p i')) /
        (ψ (s + ε • u) i₀ - p i₀) else c j i := by
    funext ε j i
    simp only [complexFinsetSumDef_9, h_step_35384]
    split_ifs with hi
    · congr 2
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have : i' ≠ i₀ := Finset.ne_of_mem_erase hi'
      simp [he, this]
    · simp [he, hi]
  have h2 : HasDerivAt (fun ε : ℂ => complexFinsetSumDef_9 ψ p i₀ (c + ε • e)) 0 0 := by
    rw [h_step_55675, hasDerivAt_pi]
    intro j
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Pi.zero_apply]
      have hM : ψ (s + (0 : ℂ) • u) i - p i ≠ 0 := by simpa using sub_ne_zero.2 aux_sym_8036
      have hN := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun i' _ =>
        ((h_step_10321 i').sub_const (p i')).const_mul (c j i')
      have hD := (hN.neg.div ((h_step_10321 i).sub_const (p i)) hM)
      convert hD using 1
      simp only [Pi.neg_apply, zero_smul, add_zero]
      have hk := aux_sym_5181 j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      have h_step_12352 : ∑ x ∈ Finset.univ.erase i, complexFinsetSumDef_9 ψ p i c j x * v x =
          ∑ x ∈ Finset.univ.erase i, c j x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [complexFinsetSumDef_9, Finset.ne_of_mem_erase hx]
      rw [h_step_12352] at hk
      simp only [complexFinsetSumDef_9, ↓reduceIte] at hk
      simp only [← hs] at hk
      have hM' : ψ s i - p i ≠ 0 := sub_ne_zero.2 aux_sym_8036
      have aux_sym_969 : (∑ x ∈ Finset.univ.erase i, c j x * v x) * (ψ s i - p i) -
          (∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x)) * v i = 0 := by
        field_simp at hk
        linear_combination hk
      rw [eq_comm, div_eq_zero_iff]
      left
      linear_combination -aux_sym_969
    · simp only [hi, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

private theorem measure_complex_eq_zero_lem_5 [Fintype ι] (U : Set (Fin d → ℂ))
    (ψ : (Fin d → ℂ) → ι → ℂ) (hψ : ∀ s ∈ U, DifferentiableAt ℂ ψ s) (p : ι → ℂ) (i₀ : ι) :
    volume {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} = 0 := by
  classical
  set aux_sym_3958 := complexFinsetSumDef_9 ψ p i₀ with h_step_2799
  let S : Set (Fin d → ι → ℂ) := {c | (fun k => c k i₀) ∈ U ∧ ψ (fun k => c k i₀) i₀ ≠ p i₀ ∧
    ∃ u : Fin d → ℂ, u ≠ 0 ∧
      ∀ j, ∑ i, aux_sym_3958 c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0}
  have hsub : {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} ⊆ aux_sym_3958 '' S := by
    rintro a ⟨s, hsU, aux_sym_8036, h_step_23817, hinj⟩
    set c : Fin d → ι → ℂ := fun j i => if i = i₀ then s j else a j i with hc
    have hcol : (fun k => c k i₀) = s := by funext k; simp [hc]
    have hca : aux_sym_3958 c = a := by
      funext j i
      by_cases hi : i = i₀
      · subst hi
        simp only [h_step_2799, complexFinsetSumDef_9, ↓reduceIte, hcol]
        have h_step_12352 : ∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x) =
            ∑ x ∈ Finset.univ.erase i, a j x * (ψ s x - p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hc, Finset.ne_of_mem_erase hx]
        rw [h_step_12352]
        have h0 : ∑ x, a j x * (ψ s x - p x) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, h_step_23817 j, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
        have hM : ψ s i - p i ≠ 0 := sub_ne_zero.2 aux_sym_8036
        rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff hM]
        linear_combination h0
      · simp [h_step_2799, complexFinsetSumDef_9, hi, hc]
    refine ⟨c, ⟨by rw [hcol]; exact hsU, by rw [hcol]; exact aux_sym_8036, ?_⟩, hca⟩
    rw [hcol, hca]
    obtain ⟨u₁, aux_sym_2424, h12, h_step_53657⟩ : ∃ u₁ aux_sym_2424 : Fin d → ℂ, (fun j => ∑ i, a j i *
        fderiv ℂ ψ s u₁ i) = (fun j => ∑ i, a j i * fderiv ℂ ψ s aux_sym_2424 i) ∧ u₁ ≠ aux_sym_2424 := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u₁, aux_sym_2424, h, aux_sym_8036⟩ := hinj
      exact ⟨u₁, aux_sym_2424, h, aux_sym_8036⟩
    refine ⟨u₁ - aux_sym_2424, sub_ne_zero.2 h_step_53657, fun j => ?_⟩
    have := congrFun h12 j
    simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  refine measure_mono_null hsub ?_
  have : (volume : Measure (Fin d → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (ι → ℂ)))
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun c => (fderiv ℂ aux_sym_3958 c).restrictScalars ℝ) (fun c hc => ?_) (fun c hc => ?_)
  · exact ((complex_deriv_lem_31 (hψ _ hc.1) hc.2.1).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  · obtain ⟨hcU, aux_sym_8036, u, hu, aux_sym_5181⟩ := hc
    have aux_sym_6647 := complex_deriv_eq_zero_of_sum_lem (hψ _ hcU) aux_sym_8036 aux_sym_5181
    by_contra aux_sym_6395
    have hunit : IsUnit ((fderiv ℂ aux_sym_3958 c).restrictScalars ℝ : (Fin d → ι → ℂ) →ₗ[ℝ]
        (Fin d → ι → ℂ)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 aux_sym_6395
    have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
    have he : (fun j i => if i = i₀ then u j else 0 : Fin d → ι → ℂ) ≠ 0 := by
      intro h0
      apply hu
      funext k
      simpa using congrFun (congrFun h0 k) i₀
    apply he
    apply hinj
    simpa using aux_sym_6647


theorem aux_lem_18520 : mvpolyIdealComplexDef_53 := by
  intro ι _ P h d 𝒢 _ h𝒢 p
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Filter.Eventually.of_forall fun a q _ hqp => absurd (Subsingleton.elim q p) hqp
  set G : Set (ι → ℂ) := {q | q ∈ zeroLocus ℂ P ∧ q ≠ p ∧ eval (𝒢.aux_sym_313 q) 𝒢.aux_sym_8326 ≠ 0}
    with hG
  have h_step_206 : ∀ q₀ ∈ G, ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ)
      (O : Set (ι → ℂ)) (i₀ : ι), IsOpen O ∧ q₀ ∈ O ∧ (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧
        (∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.aux_sym_313 x ∈ U ∧ ψ (𝒢.aux_sym_313 x) = x) ∧
        ∀ x ∈ O, x i₀ ≠ p i₀ := by
    rintro q₀ ⟨hqX, hqp, h_step_45902⟩
    obtain ⟨U, ψ, -, -, hψ, -, O, hO, h_step_54392, h_step_14987⟩ := complex_eq_of_mvpoly_ideal_lem h𝒢 hqX h_step_45902
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, q₀ i₀ ≠ p i₀ := by
      by_contra hc
      push Not at hc
      exact hqp (funext hc)
    refine ⟨U, ψ, O ∩ {x | x i₀ ≠ p i₀}, i₀,
      hO.inter (isOpen_ne_fun (continuous_apply i₀) continuous_const), ⟨h_step_54392, hi₀⟩, hψ,
      fun x hx => h_step_14987 x ⟨hx.1, hx.2.1⟩, fun x hx => hx.2⟩
  choose! U ψ O i₀ hO h_step_54392 hψ h_step_14987 hi₀ using h_step_206
  obtain ⟨T, h_step_41943, h_step_13241, h_step_13020⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := O)
    fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (h_step_54392 q hq))
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff h_step_13241).2 fun q₀ hq₀ =>
    measure_complex_eq_zero_lem_5 (U q₀) (ψ q₀)
      (fun s hs => (hψ q₀ (h_step_41943 hq₀) s hs).differentiableAt one_ne_zero) p (i₀ q₀))
  intro a ha
  simp only [Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨q, h_step_37999, hqp, h_step_45902, hni⟩ := ha
  have h_step_4172 : q ∈ G := ⟨h_step_37999.1, hqp, h_step_45902⟩
  obtain ⟨q₀, h_step_26731, h_step_27272⟩ := Set.mem_iUnion₂.1 (h_step_13020 h_step_4172)
  have h_step_16017 := h_step_41943 h_step_26731
  obtain ⟨htU, h_step_12147⟩ := h_step_14987 q₀ h_step_16017 q ⟨h_step_37999.1, h_step_27272⟩
  refine Set.mem_iUnion₂.2 ⟨q₀, h_step_26731, 𝒢.aux_sym_313 q, htU, ?_, ?_, ?_⟩
  · rw [h_step_12147]
    exact hi₀ q₀ h_step_16017 q h_step_27272
  · intro j
    rw [h_step_12147]
    have := h_step_37999.2 j
    simp only [eval_eq_of_complex_lem_4] at this
    exact this
  · intro hinj
    exact hni (of_mvpoly_ideal_lem_29 a 𝒢.aux_sym_313 (ψ q₀) (continuous_lem_219 𝒢).continuousAt
      ((hO q₀ h_step_16017).mem_nhds h_step_27272) (fun x hx => (h_step_14987 q₀ h_step_16017 x hx).2) (hψ q₀ h_step_16017 _ htU) hinj)

end aux_sym_5167.aux_sym_6953
