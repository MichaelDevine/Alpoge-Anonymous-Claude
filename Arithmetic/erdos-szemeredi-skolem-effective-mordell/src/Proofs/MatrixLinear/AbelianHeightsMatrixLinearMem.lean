module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology MatrixLinearNs262

private theorem matrix_linear_mem_of_matrix_lem_34 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ matrixAbsDef g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    exact Matrix.map_add _ Complex.add_im _ _
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem cont_eq_of_mvpoly_poly_lem_14 (h_step_hyp_61504 : IsContEqPred12) (h_step_hyp_25136 : IsMvpolyPolyContEqPred2)
    {g M : ℕ} (G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ) :
    IsDiffMatrixMatrixMemPred (fun τ => aeval (matrixDef_196 M τ) G) ∧
      ContinuousOn (fun τ => aeval (matrixDef_196 M τ) G) (matrixAbsDef g) :=
  h_step_hyp_25136 g _ (fun s τ => matrixDef_196 M τ s) (by
    rintro (c | f)
    · exact (h_step_hyp_61504 g M).1 c
    · exact (h_step_hyp_61504 g M).2 f) G

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_128 (hSI : IsMatrixAbsEventuallyPred) (h_step_hyp_61504 : IsContEqPred12)
    (h_step_hyp_25136 : IsMvpolyPolyContEqPred2) {g M : ℕ}
    (P Q : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ)
    (hP : ∃ τ, Siegel τ ∧ aeval (matrixDef_196 M τ) P ≠ 0)
    (hPQ : ∀ τ, Siegel τ →
      aeval (matrixDef_196 M τ) P * aeval (matrixDef_196 M τ) Q = 0) :
    ∀ τ, Siegel τ → aeval (matrixDef_196 M τ) Q = 0 := by
  obtain ⟨τ₀, h_step_hyp_15398, hP₀⟩ := hP
  have hcont : ContinuousWithinAt (fun τ => aeval (matrixDef_196 M τ) P) {τ | Siegel τ} τ₀ :=
    ((cont_eq_of_mvpoly_poly_lem_14 h_step_hyp_61504 h_step_hyp_25136 P).2.mono fun τ hτ => matrix_linear_mem_of_matrix_lem_34 hτ) τ₀ h_step_hyp_15398
  have coeff_ne_zero_of_val_lem : ∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, aeval (matrixDef_196 M τ) P ≠ 0 :=
    Filter.Tendsto.eventually_ne hcont hP₀
  refine hSI g _ (cont_eq_of_mvpoly_poly_lem_14 h_step_hyp_61504 h_step_hyp_25136 Q).1 τ₀ h_step_hyp_15398 ?_
  filter_upwards [coeff_ne_zero_of_val_lem, self_mem_nhdsWithin] with τ h1 h2
  exact (mul_eq_zero.1 (hPQ τ h2)).resolve_left h1

private theorem mvpoly_poly_prop_lem_142 (hJB : IsMatrixNormExistsPred12) (h_step_hyp_25404 : IsMvpolyPolyExistsPred244)
    (hBI : NormSumStruct) (hSI : IsMatrixAbsEventuallyPred) (h_step_hyp_61504 : IsContEqPred12)
    (h_step_hyp_25136 : IsMvpolyPolyContEqPred2) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
      ∃ Q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ), Q.Monic ∧
        ∀ τ, Siegel τ →
          (Q.map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) =
            0 := by
  obtain ⟨M₁, hM₁, hB⟩ := hJB g
  obtain ⟨M₂, hM₂, hI⟩ := h_step_hyp_25404 g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂, fun M hM hdvd f => ?_⟩
  obtain ⟨K, hK⟩ := hB M hM ((Nat.dvd_lcm_left _ _).trans hdvd)
  obtain ⟨h, ⟨τ₁, hτ₁, hh⟩, h_step_hyp_6472⟩ := hI M hM ((Nat.dvd_lcm_right _ _).trans hdvd)
  let F : CoreArithmeticNs3768 g M ⊕ Frame g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ :=
    fun s τ => matrixDef_196 M τ.1 s
  let ev := aeval (R := ℂ) F
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ G τ, ev G τ = aeval (matrixDef_196 M τ.1) G := by
    intro G τ
    show Pi.evalAlgHom ℂ (fun _ => ℂ) τ (aeval F G) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have : Nonempty {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} := ⟨⟨τ₁, hτ₁⟩⟩
  have : NoZeroDivisors ev.range := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨P, hP⟩ := (AlgHom.mem_range ev).1 a.2
    obtain ⟨Q, hQ⟩ := (AlgHom.mem_range ev).1 b.2
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    have hab' : ∀ τ : {τ // Siegel τ}, a.1 τ * b.1 τ = 0 := fun τ =>
      congrArg (fun x : ev.range => x.1 τ) hab
    have hP0 : ∃ τ, Siegel τ ∧ aeval (matrixDef_196 M τ) P ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      apply ha
      apply Subtype.ext
      funext τ
      show a.1 τ = 0
      rw [← hP, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact hc τ.1 τ.2
    have h_ne_zero_hyp_604 := matrix_linear_eq_zero_of_mvpoly_poly_lem_128 hSI h_step_hyp_61504 h_step_hyp_25136 P Q hP0 fun τ hτ => by
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 P ⟨τ, hτ⟩, ← matrix_linear_eq_of_mvpoly_poly_lem_12 Q ⟨τ, hτ⟩, hP, hQ]
      exact hab' ⟨τ, hτ⟩
    apply Subtype.ext
    funext τ
    show b.1 τ = 0
    rw [← hQ, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact h_ne_zero_hyp_604 τ.1 τ.2
  have : IsDomain ev.range := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  let ρ := ev.rangeRestrict
  let e := Fintype.equivFin (CoreArithmeticNs3768 g M)
  let s : Fin (Fintype.card (CoreArithmeticNs3768 g M)) → ev.range :=
    fun j => ρ (X (Sum.inl (e.symm j)))
  have hρ : ∀ G τ, (ρ G).1 τ = aeval (matrixDef_196 M τ.1) G := fun G τ => matrix_linear_eq_of_mvpoly_poly_lem_12 G τ
  have infPlaceFinPlaceDiscrDef : ρ h ≠ 0 := by
    intro h0
    apply hh
    have := congrArg (fun x : ev.range => x.1 ⟨τ₁, hτ₁⟩) h0
    simp only [hρ] at this
    rw [← coe_aeval_eq_eval]
    exact this
  have hbound : ∀ φ : ev.range →ₐ[ℂ] ℂ, φ (ρ h) ≠ 0 →
      ‖φ (ρ (X (Sum.inr f)))‖ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ abelianHeightsDef_282 g := by
    intro φ h_ne_zero_hyp_700
    let x : CoreArithmeticNs3768 g M ⊕ Frame g M → ℂ := fun i => φ (ρ (X i))
    have hφ : ∀ G, φ (ρ G) = eval x G := by
      intro G
      have hc : φ.comp ρ = aeval x := MvPolynomial.algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, x]
      rw [← coe_aeval_eq_eval, ← hc]
      rfl
    have hrel : ∀ G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ,
        (∀ τ, Siegel τ → eval (matrixDef_196 M τ) G = 0) → eval x G = 0 := by
      intro G hG
      have : ρ G = 0 := by
        apply Subtype.ext
        funext τ
        show (ρ G).1 τ = 0
        rw [hρ]
        exact hG τ.1 τ.2
      rw [← hφ, this, map_zero]
    obtain ⟨τ, hτ, t, hx⟩ := h_step_hyp_6472 x hrel (by rwa [← hφ])
    obtain ⟨c, hc⟩ := hK τ hτ f
    have hr : φ (ρ (X (Sum.inr f))) = t ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M τ f := by
      rw [hφ, eval_X, hx]
      rfl
    have mvpoly_poly_supp_mem_lem_114 : φ (s (e c)) = t * matrixDef_668 M τ c := by
      show φ (ρ (X (Sum.inl (e.symm (e c))))) = _
      rw [hφ, eval_X, hx, Equiv.symm_apply_apply]
      rfl
    have hle : ‖φ (s (e c))‖ ≤ 1 + ∑ j, ‖φ (s j)‖ := by
      have := Finset.single_le_sum (f := fun j => ‖φ (s j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ (e c))
      linarith
    have h_eq_hyp_8676 : ‖matrixDetMatrixDef_8 M τ f‖ ≤ |K| * ‖matrixDef_668 M τ c‖ ^ abelianHeightsDef_282 g :=
      hc.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
    calc ‖φ (ρ (X (Sum.inr f)))‖ = ‖t‖ ^ abelianHeightsDef_282 g * ‖matrixDetMatrixDef_8 M τ f‖ := by
          rw [hr, norm_mul, norm_pow]
      _ ≤ ‖t‖ ^ abelianHeightsDef_282 g * (|K| * ‖matrixDef_668 M τ c‖ ^ abelianHeightsDef_282 g) :=
          mul_le_mul_of_nonneg_left h_eq_hyp_8676 (by positivity)
      _ = |K| * ‖φ (s (e c))‖ ^ abelianHeightsDef_282 g := by
          rw [mvpoly_poly_supp_mem_lem_114, norm_mul, mul_pow]
          ring
      _ ≤ |K| * (1 + ∑ j, ‖φ (s j)‖) ^ abelianHeightsDef_282 g :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle _) (abs_nonneg K)
  have hint := hBI ev.range _ (abelianHeightsDef_282 g) s (ρ (X (Sum.inr f))) (ρ h) |K| infPlaceFinPlaceDiscrDef hbound
  rw [Algebra.adjoin_range_eq_range_aeval] at hint
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hint
  have hlift : p ∈ Polynomial.lifts (aeval s).rangeRestrict.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun n => (aeval s).rangeRestrict_surjective (p.coeff n)
  obtain ⟨q, h_step_hyp_9986, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift matrix_linear_eq_lem_7668
  have polynomial_rings_eq_lem_1442 : q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f))) = 0 := by
    rw [← h_step_hyp_9986, Polynomial.eval₂_map] at hp
    exact hp
  refine ⟨q.map (rename e.symm).toRingHom, hqm.map _, fun τ hτ => ?_⟩
  let h_step_hyp_26344 : ev.range →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) ⟨τ, hτ⟩).comp ev.range.val
  have hcomp : (aeval (R := ℂ) (matrixDef_668 M τ)).comp (rename e.symm) = h_step_hyp_26344.comp (aeval s) :=
    MvPolynomial.algHom_ext fun j => by
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact ((hρ (X (Sum.inl (e.symm j))) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
  calc ((q.map (rename e.symm).toRingHom).map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval
        (matrixDetMatrixDef_8 M τ f)
      = q.eval₂ (((aeval (R := ℂ) (matrixDef_668 M τ)).comp (rename e.symm)).toRingHom)
          (matrixDetMatrixDef_8 M τ f) := by
        rw [Polynomial.map_map, Polynomial.eval_map]
        rfl
    _ = q.eval₂ (h_step_hyp_26344.toRingHom.comp (aeval s : _ →ₐ[ℂ] ev.range).toRingHom)
          (h_step_hyp_26344 (ρ (X (Sum.inr f)))) := by
        rw [hcomp]
        congr 1
        exact ((hρ (X (Sum.inr f)) ⟨τ, hτ⟩).trans (aeval_X _ _)).symm
    _ = h_step_hyp_26344.toRingHom (q.eval₂ (aeval s : _ →ₐ[ℂ] ev.range).toRingHom (ρ (X (Sum.inr f)))) :=
        (Polynomial.hom_eval₂ _ _ _ _).symm
    _ = 0 := by rw [polynomial_rings_eq_lem_1442, map_zero]


private def mvpolyPolySuppDef_2 {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ G.support, monomial d (ℓ (G.coeff d))

private theorem coeff_eq_of_mvpoly_poly_lem_226 {ι : Type} (ℓ : ℂ →+ ℂ) (G : MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    (mvpolyPolySuppDef_2 ℓ G).coeff d = ℓ (G.coeff d) := by
  classical
  rw [mvpolyPolySuppDef_2, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private def mvpolyPolyDef_866 {ι : Type} (ℓ : ℂ →+ ℂ) : MvPolynomial ι ℂ →+ MvPolynomial ι ℂ where
  toFun := mvpolyPolySuppDef_2 ℓ
  map_zero' := by ext d; simp [coeff_eq_of_mvpoly_poly_lem_226]
  map_add' G H := by ext d; simp [coeff_eq_of_mvpoly_poly_lem_226]

private theorem matrix_linear_eq_lem_5090 {ι : Type} (ℓ : ℂ →+ ℂ) (u : ι →₀ ℕ) (a : ℂ) :
    mvpolyPolyDef_866 ℓ (monomial u a) = monomial u (ℓ a) := by
  classical
  ext d
  simp only [mvpolyPolyDef_866, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_eq_of_mvpoly_poly_lem_226]
  rw [coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem matrix_linear_eq_of_mvpoly_poly_lem_118 {ι κ : Type} (ℓ : ℂ →+ ℂ) (p : MvPolynomial ι ℂ)
    (b : κ) (i : ℕ) :
    mvpolyPolyDef_866 ℓ (rename (Sum.inl : ι → ι ⊕ κ) p * X (Sum.inr b) ^ i) =
      rename Sum.inl (mvpolyPolyDef_866 ℓ p) * X (Sum.inr b) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    simp only [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      matrix_linear_eq_lem_5090]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private theorem matrix_linear_eq_lem_4148 (φ : ℂ →ₗ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ)
    (c r : ℂ) (hr : r ∈ algebraicClosure ℚ ℂ) :
    ((φ (c * r) : algebraicClosure ℚ ℂ) : ℂ) = r * (φ c : ℂ) := by
  have h : c * r = (⟨r, hr⟩ : algebraicClosure ℚ ℂ) • c := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [h, map_smul, smul_eq_mul]
  rfl

private theorem mvpoly_poly_eq_lem_2422 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M)
    (Q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ)) :
    aeval (matrixDef_196 M τ) (Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f))) =
      (Q.map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (matrixDef_196 M τ)).toRingHom _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp [matrixDef_196]
    · simp [matrixDef_196]
  · simp [matrixDef_196]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_438 (hRA : IsMvpolyPolySubmoduleEqZeroPred2) {g M : ℕ} (hM : 0 < M)
    (f : Frame g M) (Q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ)) (hQ : Q.Monic)
    (core_arithmetic_eq_lem_15176 : ∀ τ, Siegel τ →
      (Q.map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0) :
    ∃ Q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ), Q'.Monic ∧
      (∀ i d, IsAlgebraic ℚ ((Q'.coeff i).coeff d)) ∧
      ∀ τ, Siegel τ →
        (Q'.map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (algebraicClosure ℚ ℂ) ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective)
  have hφ1 : φ 1 = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa using this
  let ℓ : ℂ →+ ℂ :=
    { toFun := fun z => ((φ z : algebraicClosure ℚ ℂ) : ℂ)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hℓ : ∀ z, ℓ z = ((φ z : algebraicClosure ℚ ℂ) : ℂ) := fun _ => rfl
  have h_le_hyp_13276 : ℓ 1 = 1 := by rw [hℓ, hφ1]; rfl
  set G : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ :=
    Q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) with h_step_hyp_17858
  have hG : ∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G = 0 := fun τ hτ => by
    rw [h_step_hyp_17858, mvpoly_poly_eq_lem_2422]; exact core_arithmetic_eq_lem_15176 τ hτ
  have key : ∀ x ∈ Submodule.span ℂ {G' : MvPolynomial (CoreArithmeticNs3768 g M ⊕ Frame g M) ℂ |
      (∀ τ, Siegel τ → aeval (matrixDef_196 M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}, ∀ c : ℂ, ∀ τ, Siegel τ →
      aeval (matrixDef_196 M τ) (mvpolyPolyDef_866 ℓ (c • x)) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro c τ hτ
      have hx' : mvpolyPolyDef_866 ℓ (c • x) = ℓ c • x := by
        ext d
        simp only [mvpolyPolyDef_866, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_eq_of_mvpoly_poly_lem_226,
          coeff_smul, smul_eq_mul, hℓ]
        rw [matrix_linear_eq_lem_4148 φ c _ (mem_algebraicClosure_iff.mpr (hx.2 d)), mul_comm]
      rw [hx', map_smul, hx.1 τ hτ, smul_zero]
    | zero => intro c τ hτ; simp
    | add x y _ _ hx hy =>
      intro c τ hτ
      rw [smul_add, map_add, map_add, hx c τ hτ, hy c τ hτ, add_zero]
    | smul a x _ hx =>
      intro c τ hτ
      rw [smul_smul]
      exact hx _ τ hτ
  set n := Q.natDegree
  let Q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (mvpolyPolyDef_866 ℓ (Q.coeff i))
  have hcoeff : ∀ j, Q'.coeff j = mvpolyPolyDef_866 ℓ (Q.coeff j) := by
    intro j
    simp only [Q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]
  have IsPolyCoeffNatDegLePred6 : Q'.natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN, map_zero]
  have matrix_linear_le_lem_796 : mvpolyPolyDef_866 ℓ (1 : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) = 1 := by
    rw [← C_1, ← monomial_zero', matrix_linear_eq_lem_5090, h_le_hyp_13276]
  have hmonic : Q'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n IsPolyCoeffNatDegLePred6
      (by rw [hcoeff, hQ.coeff_natDegree, matrix_linear_le_lem_796])
  refine ⟨Q', hmonic, fun i d => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff]
    simp only [mvpolyPolyDef_866, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_eq_of_mvpoly_poly_lem_226, hℓ]
    exact mem_algebraicClosure_iff.mp (SetLike.coe_mem _)
  · rw [← mvpoly_poly_eq_lem_2422]
    have hsum : Q'.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr f)) = mvpolyPolyDef_866 ℓ G := by
      rw [h_step_hyp_17858, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self n), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_118, hcoeff]
    rw [hsum]
    simpa using key G (hRA g M hM G hG) 1 τ hτ


private theorem matrix_linear_prop_of_mvpoly_poly_lem_488 {Y ι : Type} (θ : ι → Y → ℂ)
    (p : MvPolynomial ι ℂ) (halg : ∀ d, IsAlgebraic ℚ (p.coeff d)) :
    IsIntegral (aeval (R := ℚ) θ).range (aeval (R := ℂ) θ p) := by
  have hθ : ∀ i, IsIntegral (aeval (R := ℚ) θ).range (θ i) := fun i =>
    (isIntegral_algebraMap (R := (aeval (R := ℚ) θ).range)
      (x := (⟨θ i, ⟨X i, aeval_X _ _⟩⟩ : (aeval (R := ℚ) θ).range)))
  have hc : ∀ c : ℂ, IsAlgebraic ℚ c →
      IsIntegral (aeval (R := ℚ) θ).range (algebraMap ℂ (Y → ℂ) c) := by
    intro c hc
    have h1 : IsIntegral ℚ (algebraMap ℂ (Y → ℂ) c) :=
      (hc.isIntegral).map ((Algebra.ofId ℂ (Y → ℂ)).restrictScalars ℚ)
    exact h1.tower_top
  rw [p.as_sum, map_sum]
  refine IsIntegral.sum _ fun d _ => ?_
  rw [aeval_monomial]
  refine (hc _ (halg d)).mul ?_
  rw [Finsupp.prod]
  exact IsIntegral.prod _ fun i _ => (hθ i).pow _

private theorem matrix_linear_prop_of_mvpoly_poly_lem_494 {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (Q : Polynomial (MvPolynomial ι ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0) :
    IsIntegral (aeval (R := ℚ) θ).range w := by
  set R₀ := (aeval (R := ℚ) θ).range
  set I := integralClosure R₀ (Y → ℂ)
  have hlift : Q.map (aeval (R := ℂ) θ).toRingHom ∈ Polynomial.lifts (algebraMap I (Y → ℂ)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, matrix_linear_prop_of_mvpoly_poly_lem_488 θ _ (halg n)⟩, rfl⟩
  obtain ⟨p, h_ideal_eq_hyp_16, -, matrix_linear_eq_lem_7668⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hQ.map _)
  have hI : IsIntegral I w := ⟨p, matrix_linear_eq_lem_7668, by rw [← Polynomial.eval_map, h_ideal_eq_hyp_16, hw]⟩
  exact isIntegral_trans w hI

private theorem matrix_linear_prop_lem_2384 {Y ι : Type} (θ : ι → Y → ℂ) (w : Y → ℂ)
    (hw : IsIntegral (aeval (R := ℚ) θ).range w) :
    ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧
      q.eval₂ (aeval (R := ℚ) θ).toRingHom w = 0 := by
  obtain ⟨p, matrix_linear_eq_lem_7668, h_eq_hyp_6708⟩ := hw
  have hsurj : Function.Surjective (aeval (R := ℚ) θ).rangeRestrict.toRingHom :=
    AlgHom.rangeRestrict_surjective _
  have hlift : p ∈ Polynomial.lifts (aeval (R := ℚ) θ).rangeRestrict.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => hsurj _
  obtain ⟨q, h_step_hyp_9986, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift matrix_linear_eq_lem_7668
  refine ⟨q, hqm, ?_⟩
  rw [← h_step_hyp_9986, Polynomial.eval₂_map] at h_eq_hyp_6708
  exact h_eq_hyp_6708

private theorem matrix_linear_prop_of_mvpoly_poly_lem_304 {g M : ℕ} (f : Frame g M)
    (Q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℂ)) (hQ : Q.Monic)
    (halg : ∀ i d, IsAlgebraic ℚ ((Q.coeff i).coeff d))
    (core_arithmetic_eq_lem_15176 : ∀ τ, Siegel τ →
      (Q.map (aeval (R := ℂ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0) :
    ∃ q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q.Monic ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0 := by
  set θ : CoreArithmeticNs3768 g M → {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ :=
    fun c τ => matrixDef_668 M τ.1 c
  set w : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} → ℂ := fun τ => matrixDetMatrixDef_8 M τ.1 f
  have hw : (Q.map (aeval (R := ℂ) θ).toRingHom).eval w = 0 := by
    funext τ
    have h := core_arithmetic_eq_lem_15176 τ.1 τ.2
    rw [Polynomial.eval_map] at h ⊢
    rw [Pi.zero_apply, ← h]
    have := Polynomial.hom_eval₂ Q (aeval (R := ℂ) θ).toRingHom
      (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) τ) w
    refine this.trans ?_
    congr 1
    have hc := MvPolynomial.comp_aeval (R := ℂ) θ (Pi.evalAlgHom ℂ
      (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) τ)
    exact congrArg AlgHom.toRingHom hc
  obtain ⟨q, hqm, hq⟩ := matrix_linear_prop_lem_2384 θ w
    (matrix_linear_prop_of_mvpoly_poly_lem_494 θ w Q hQ halg hw)
  refine ⟨q, hqm, fun τ hτ => ?_⟩
  have h := congrFun hq ⟨τ, hτ⟩
  rw [Polynomial.eval_map]
  have := Polynomial.hom_eval₂ q (aeval (R := ℚ) θ).toRingHom
    (Pi.evalRingHom (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) ⟨τ, hτ⟩) w
  rw [Pi.zero_apply] at h
  rw [← h]
  refine (this.trans ?_).symm
  congr 1
  have hc := MvPolynomial.comp_aeval (R := ℚ) θ (Pi.evalAlgHom ℚ
    (fun _ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} => ℂ) ⟨τ, hτ⟩)
  exact congrArg AlgHom.toRingHom hc


private lemma deg_eq_lem_2 {g M : ℕ} (f : Frame g M)
    (a : CoreArithmeticNs3768 g M →₀ ℕ) (i : ℕ) :
    Finsupp.weight (polynomialRingsDef_156 g M)
        (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) =
      a.degree + abelianHeightsDef_282 g * i := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [polynomialRingsDef_156, Finsupp.sum, Finsupp.degree_apply, smul_eq_mul, mul_comm]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_326 {g M : ℕ} (f : Frame g M)
    (p : MvPolynomial (CoreArithmeticNs3768 g M) ℚ) {i m : ℕ} (hi : abelianHeightsDef_282 g * i ≤ m) :
    weightedHomogeneousComponent (polynomialRingsDef_156 g M) m
        (rename Sum.inl p * X (Sum.inr f) ^ i) =
      rename Sum.inl (homogeneousComponent (m - abelianHeightsDef_282 g * i) p) * X (Sum.inr f) ^ i := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have hw := deg_eq_lem_2 f a i
    have hL : IsWeightedHomogeneous (polynomialRingsDef_156 g M)
        (monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (Sum.inr f) i) c)
        (a.degree + abelianHeightsDef_282 g * i) := isWeightedHomogeneous_monomial _ _ _ hw
    have hR : IsHomogeneous (monomial a c) a.degree :=
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    by_cases h : a.degree = m - abelianHeightsDef_282 g * i
    · have hm : a.degree + abelianHeightsDef_282 g * i = m := by omega
      rw [← h, homogeneousComponent_eq_self hR, rename_monomial, monomial_mul_monomial, mul_one]
      conv_lhs => rw [← hm]
      rw [hL.weightedHomogeneousComponent_same]
    · rw [hL.weightedHomogeneousComponent_ne _ (by omega), homogeneousComponent_of_mem hR]
      simp [Ne.symm h]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

private lemma matrix_linear_eq_of_mvpoly_poly_lem_114 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ R) :
    map φ (weightedHomogeneousComponent w m p) = weightedHomogeneousComponent w m (map φ p) := by
  classical
  ext d
  simp only [coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma matrix_linear_prop_of_mvpoly_poly_lem_428 {g M : ℕ} (f : Frame g M)
    (q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ)) (τ : Matrix (Fin g) (Fin g) ℂ) :
    aeval (R := ℚ) (matrixDef_196 M τ)
        (q.eval₂ (rename (R := ℚ)
          (Sum.inl : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M ⊕ Frame g M)).toRingHom
          (X (Sum.inr f))) =
      (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) := by
  rw [Polynomial.eval_map]
  change (aeval (R := ℚ) (matrixDef_196 M τ)).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext p
    · simp
    · simp [matrixDef_196]
  · simp [matrixDef_196]

private theorem matrix_linear_prop_of_mvpoly_poly_lem_490 (h_step_hyp_20798 : IsMvpolyPolyEqZeroPred6) {g M : ℕ} (hg : 1 ≤ g) (h2 : 2 ∣ M)
    (hM : 0 < M) (f : Frame g M) (q : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ))
    (hq : q.Monic)
    (core_arithmetic_eq_lem_15176 : ∀ τ, Siegel τ →
      (q.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0) :
    ∃ q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ), q'.Monic ∧
      (∀ i, (q'.coeff i).IsHomogeneous (abelianHeightsDef_282 g * (q'.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q'.map (aeval (R := ℚ) (matrixDef_668 M τ)).toRingHom).eval (matrixDetMatrixDef_8 M τ f) = 0 := by
  set n := q.natDegree with hn
  set k := abelianHeightsDef_282 g
  set q' : Polynomial (MvPolynomial (CoreArithmeticNs3768 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.monomial i (homogeneousComponent (k * (n - i)) (q.coeff i))
  have hcoeff : ∀ i, q'.coeff i = homogeneousComponent (k * (n - i)) (q.coeff i) := by
    intro i
    simp only [q', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hn1 : q'.coeff n = 1 := by
    rw [hcoeff, Nat.sub_self, mul_zero, homogeneousComponent_zero, hn, hq.coeff_natDegree]
    simp
  have IsPolyCoeffNatDegLePred6 : q'.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero]
  have h_step_hyp_18768 : q'.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n IsPolyCoeffNatDegLePred6 hn1
  have log_height_abs_le_lem : q'.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero IsPolyCoeffNatDegLePred6 (by rw [hn1]; exact one_ne_zero)
  refine ⟨q', h_step_hyp_18768, fun i => ?_, fun τ hτ => ?_⟩
  · rw [hcoeff, log_height_abs_le_lem]
    exact homogeneousComponent_isHomogeneous _ _
  set ι := (rename (R := ℚ)
    (Sum.inl : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M ⊕ Frame g M)).toRingHom
  have hcomp : weightedHomogeneousComponent (polynomialRingsDef_156 g M) (k * n)
      (q.eval₂ ι (X (Sum.inr f))) = q'.eval₂ ι (X (Sum.inr f)) := by
    rw [Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range' ι (n := n + 1) (by omega), map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have core_arithmetic_prop_lem_2620 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_326 f _ (Nat.mul_le_mul_left k core_arithmetic_prop_lem_2620), hcoeff,
      mul_tsub]
  rw [← matrix_linear_prop_of_mvpoly_poly_lem_428, ← hcomp, ← aeval_map_algebraMap (A := ℂ),
    matrix_linear_eq_of_mvpoly_poly_lem_114]
  refine h_step_hyp_20798 g M hg h2 hM _ (fun τ' hτ' => ?_) _ τ hτ
  rw [aeval_map_algebraMap, matrix_linear_prop_of_mvpoly_poly_lem_428]
  exact core_arithmetic_eq_lem_15176 τ' hτ'

theorem matrix_linear_eq_lem_4064 : IsMatrixLinearEqPred208 := by
  intro hJB h_step_hyp_25404 hBI h_step_hyp_20798 hRA hSI h_step_hyp_61504 h_step_hyp_25136 g hg
  obtain ⟨M₁, hM₁, h⟩ := mvpoly_poly_prop_lem_142 hJB h_step_hyp_25404 hBI hSI h_step_hyp_61504 h_step_hyp_25136 g
  refine ⟨Nat.lcm M₁ 2, Nat.lcm_pos hM₁ two_pos, fun M hM hdvd f => ?_⟩
  obtain ⟨Q, hQ, core_arithmetic_eq_lem_15176⟩ := h M hM ((Nat.dvd_lcm_left _ _).trans hdvd) f
  obtain ⟨Q', hQ', halg, hv'⟩ := matrix_linear_prop_of_mvpoly_poly_lem_438 hRA hM f Q hQ core_arithmetic_eq_lem_15176
  obtain ⟨q, hq, h_le_hyp_120⟩ := matrix_linear_prop_of_mvpoly_poly_lem_304 f Q' hQ' halg hv'
  exact matrix_linear_prop_of_mvpoly_poly_lem_490 h_step_hyp_20798 (by omega) ((Nat.dvd_lcm_right _ _).trans hdvd) hM f q hq h_le_hyp_120

end Arithmetic2.AbelianHeights
