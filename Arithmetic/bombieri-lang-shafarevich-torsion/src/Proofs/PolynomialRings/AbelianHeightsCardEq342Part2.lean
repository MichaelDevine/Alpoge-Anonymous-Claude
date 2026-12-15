module

public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem card_eq_lem_342 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem mvpoly_poly_eq_of_matrix_lem_6 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixSumMatrixDef_22 τ 0 = τ := by
  simp [matrixSumMatrixDef_22]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_852 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2 := by
  simp only [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem polynomial_rings_nonempty_lem_6 {M : ℕ} {T : Finset (CoreArithmeticNs3768 g M)}
    (hT : IsMvpolyPolyAbsLtPred M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem polynomial_rings_subset_lem_42 (g M : ℕ) :
    IsMvpolyPolyIdealExistsPred112 g M ⊆ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1060 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_504 {ι : Type} {d : ℕ} (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def matrixDef_348 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (matrixDef_580 g → ℂ)) : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * matrixDef_668 M (matrixSumMatrixDef_22 τ w.2) c)
    (fun f => w.1 ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M (matrixSumMatrixDef_22 τ w.2) f)

private theorem polynomial_rings_eq_of_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : CoreArithmeticNs3768 g M}
    {L : (matrixDef_580 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) L 0) (p : matrixDef_580 g) :
    L (Pi.single p 1) = 2 * Real.pi * I * matrixDef_464 M τ c p := by
  have h_step_hyp_45128 : (fun t : ℂ => matrixDef_668 M (τ + t • matrixDef_632 p) c) =
      (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ) := by
    funext t
    simp [matrixSumMatrixDef_22, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : matrixDef_580 g → ℂ)
  have h2 : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : matrixDef_580 g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← h_step_hyp_45128] at hd
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [matrixDef_464, hd.deriv, mul_div_cancel₀ _ h_ne_zero_hyp_818]

private theorem deriv_sum_eq_of_diff_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : CoreArithmeticNs3768 g M}
    (hθ : DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0)
    (v : matrixDef_580 g → ℂ) :
    fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * matrixDef_464 M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← polynomial_rings_eq_of_matrix_lem hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem deriv_inj_prop_of_diff_matrix_lem {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : matrixDetMatrixDef_8 M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (matrixDef_348 M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (matrixDef_348 M τ) (s, 0)) := by
  set L := fderiv ℂ (matrixDef_348 M τ) (s, 0)
  have hcomp : ∀ (c : CoreArithmeticNs3768 g M) (u : ℂ × (matrixDef_580 g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * matrixDef_464 M τ c p) +
        matrixDef_668 M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (matrixDef_580 g → ℂ) =>
        w.1 * matrixDef_668 M (matrixSumMatrixDef_22 τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (matrixDef_580 g → ℂ) =>
        matrixDef_668 M (matrixSumMatrixDef_22 τ w.2) c)
        ((fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (matrixDef_580 g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (matrixDef_580 g → ℂ) → matrixDef_580 g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (matrixDef_580 g → ℂ)) (s, 0) := hasFDerivAt_snd
        have h_step_hyp_27092 : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c)
            (fderiv ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (matrixDef_580 g → ℂ))) := (hθ c).hasFDerivAt
        exact h_step_hyp_27092.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (matrixDef_580 g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, mvpoly_poly_eq_of_matrix_lem_6] at h3
    rw [h3, deriv_sum_eq_of_diff_matrix_lem (hθ c)]
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (matrixDef_580 g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun a t : Option (matrixDef_580 g) =>
      t.elim (matrixDef_668 M τ (f a)) fun p => matrixDef_464 M τ (f a) p).det ≠ 0 := hf
  have h_eq_hyp_822 : (Matrix.of fun a t : Option (matrixDef_580 g) =>
      t.elim (matrixDef_668 M τ (f a)) fun p => matrixDef_464 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, matrixDef_464 M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * matrixDef_464 M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 h_eq_hyp_822
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs h_ne_zero_hyp_818)

private theorem polynomial_rings_prop_of_matrix_lem_30 {M : ℕ}
    (h_step_hyp_46816 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0)
    (hθ : IsMatrixNormExistsPred6) (hW : IsMatrixNormExistsPred4) (h_step_hyp_1060 : MvpolyPolyIdealStruct150)
    {T : Finset (CoreArithmeticNs3768 g M)} (hT : IsMvpolyPolyAbsLtPred M T) {d : ℕ}
    (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_92 g M) (rename Sum.inl (mvpolyPolyProdDef_52 T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ}
    (hy : y ∈ IsMvpolyPolyIdealExistsPred112 g M) (hD : eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (mvpolyPolyIdealDef_92 g M) ∩ O ⊆ IsMvpolyPolyIdealExistsPred112 g M := by
  have hy0 := polynomial_rings_subset_lem_42 g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := polynomial_rings_nonempty_lem_6 hT
    apply hh
    rw [eval_rename, mvpolyPolyProdDef_52, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := h_step_hyp_46816 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (matrixDef_580 g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (matrixDef_580 g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, matrixDef_348 M τ w ∈ IsMvpolyPolyIdealExistsPred112 g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (matrixDef_348 M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : matrixDef_580 g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (matrixDef_348 M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have zmodDef_48 : matrixDef_348 M τ (s, 0) = Sum.elim (fun c => s * matrixDef_668 M τ c)
      (fun f => s ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f) := by
    simp only [matrixDef_348, mvpoly_poly_eq_of_matrix_lem_6]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (matrixDef_580 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_342]
    omega
  obtain ⟨O, hO, h_step_hyp_58366⟩ := h_step_hyp_1060 _ _ _ d 𝒢 h𝒢 (ℂ × (matrixDef_580 g → ℂ)) hdim
    (matrixDef_348 M τ) V (s, 0) hV hw₀ hsmooth
    (deriv_inj_prop_of_diff_matrix_lem hs hf hθ₀ hΦ)
    (fun w hw => polynomial_rings_subset_lem_42 g M (hcone w hw)) (by rwa [zmodDef_48])
  rw [zmodDef_48] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h_step_hyp_58366 hz
  rw [← hwz]
  exact hcone w hw

private theorem polynomial_rings_le_of_mvpoly_poly_lem_114 (h_step_hyp_37214 : IsMvpolyPolyExistsPred282) {M : ℕ}
    {h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_92 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, h_step_hyp_37434⟩ := h_step_hyp_37214 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact h_step_hyp_37434

private theorem polynomial_rings_prop_of_matrix_lem_12 {M : ℕ}
    (h_step_hyp_46816 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0)
    (h_step_hyp_37214 : IsMvpolyPolyExistsPred282) (hθ : IsMatrixNormExistsPred6) (hW : IsMatrixNormExistsPred4)
    (h_step_hyp_9172 : ∀ x ∈ closure (IsMvpolyPolyIdealExistsPred112 g M),
      (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred112 g M)
    (h_step_hyp_32106 : IsMvpolyPolyIrredNeZeroPred) (h_step_hyp_1060 : MvpolyPolyIdealStruct150)
    {T : Finset (CoreArithmeticNs3768 g M)} (hT : IsMvpolyPolyAbsLtPred M T) {d : ℕ}
    (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_92 g M) (rename Sum.inl (mvpolyPolyProdDef_52 T))) :
    zeroLocus ℂ (mvpolyPolyIdealDef_92 g M) ∩ {y | eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} ⊆
      IsMvpolyPolyIdealExistsPred112 g M := by
  have hd := polynomial_rings_le_of_mvpoly_poly_lem_114 h_step_hyp_37214 𝒢 h𝒢
  obtain ⟨h_step_hyp_18768, hirr, hD0, hind, -, h_norm_lt_hyp_86, hnum, hsurj, hsep⟩ := id h𝒢
  set CoreArithmeticNs1474 := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧ mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected CoreArithmeticNs1474 := h_step_hyp_32106 d 𝒢.eqn 𝒢.matrix_linear_eq_lem_10600 h_step_hyp_18768 hirr hD0 hsep
  have : ConnectedSpace CoreArithmeticNs1474 := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ :=
    fun p i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) p.1 p.2 / eval p.1 𝒢.matrix_linear_eq_lem_10600
  have hinv : ∀ y ∈ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M), eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      inv (𝒢.combinatorics_graph_eq_of_finrank_lem y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem y) (eval y 𝒢.sep) / eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ CoreArithmeticNs1474, inv p ∈ zeroLocus ℂ (mvpolyPolyIdealDef_92 g M) ∧
      𝒢.combinatorics_graph_eq_of_finrank_lem (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : CoreArithmeticNs1474 => inv p.1 :=
    continuous_pi fun i => ((polynomial_rings_eq_of_mvpoly_poly_lem_852 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set CoreArithmeticNs1474 := {p | inv p.1 ∈ IsMvpolyPolyIdealExistsPred112 g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (IsMvpolyPolyIdealExistsPred112 g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact h_step_hyp_9172 _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, h_step_hyp_58366⟩ := polynomial_rings_prop_of_matrix_lem_30 h_step_hyp_46816 hθ hW h_step_hyp_1060 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact h_step_hyp_58366 ⟨(hcov q.1 q.2).1, hq⟩
  have coeff_ne_zero_of_val_lem : S.Nonempty := by
    have hnot := hind 𝒢.matrix_linear_eq_lem_10600 hD0
    simp only [mvpolyPolyIdealDef_92, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, h_step_hyp_12788⟩ := hnot
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1060, polynomial_rings_eq_of_mvpoly_poly_lem_504] at h_step_hyp_12788
    have h_step_hyp_21172 := polynomial_rings_subset_lem_42 g M hz
    refine ⟨⟨(𝒢.combinatorics_graph_eq_of_finrank_lem z, eval z 𝒢.sep), h_step_hyp_12788, h_norm_lt_hyp_86 z h_step_hyp_21172⟩, ?_⟩
    change inv (𝒢.combinatorics_graph_eq_of_finrank_lem z, eval z 𝒢.sep) ∈ IsMvpolyPolyIdealExistsPred112 g M
    rw [hinv z h_step_hyp_21172 h_step_hyp_12788]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left coeff_ne_zero_of_val_lem.ne_empty
  rintro y ⟨hy, h_mem_hyp_2138⟩
  have hmem : (⟨(𝒢.combinatorics_graph_eq_of_finrank_lem y, eval y 𝒢.sep), h_mem_hyp_2138, h_norm_lt_hyp_86 y hy⟩ : CoreArithmeticNs1474) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.combinatorics_graph_eq_of_finrank_lem y, eval y 𝒢.sep) ∈ IsMvpolyPolyIdealExistsPred112 g M at hmem
  rwa [hinv y hy h_mem_hyp_2138] at hmem

theorem polynomial_rings_eq_lem_2916 : IsPolynomialRingsEqPred42 := by
  intro h_step_hyp_23672 h_step_hyp_37214 h_step_hyp_57642 hθ hW h_step_hyp_20934 h_step_hyp_7970 h_step_hyp_35448 h_step_hyp_32106 h_step_hyp_1060 g
  obtain ⟨M₁, hM₁, h_step_hyp_46816⟩ := h_step_hyp_57642 g
  obtain ⟨M₂, hM₂, h_step_hyp_9172⟩ := h_step_hyp_20934 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM log_height_le_lem_26 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have h_eq_hyp_7846 := h_step_hyp_9172 M hM (dvd_trans (dvd_mul_left _ _) log_height_le_lem_26)
  refine h_eq_hyp_7846 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (mvpolyPolyProdDef_52 T) ∉ mvpolyPolyIdealDef_92 g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1060, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := h_step_hyp_7970 _ _ (h_step_hyp_23672 g M) _ hh
  exact closure_mono (polynomial_rings_prop_of_matrix_lem_12
    (h_step_hyp_46816 M hM (dvd_trans (dvd_mul_right _ _) log_height_le_lem_26)) h_step_hyp_37214 hθ hW h_eq_hyp_7846 h_step_hyp_32106 h_step_hyp_1060 hT 𝒢 h𝒢)
    (h_step_hyp_35448 _ _ _ d 𝒢 (h_step_hyp_23672 g M) h𝒢 hx)

end Arithmetic2.AbelianHeights
