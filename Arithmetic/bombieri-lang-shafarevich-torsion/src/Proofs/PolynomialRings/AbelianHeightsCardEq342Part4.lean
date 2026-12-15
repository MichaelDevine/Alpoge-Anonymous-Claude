module

public import Proofs.PolynomialRings.AbelianHeightsMatrix878

public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

private theorem card_eq_lem_342 (g : ℕ) : Fintype.card (matrixDef_580 g) = g * (g + 1) / 2 := by
  have artin_galois_le_lem_3434 : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (matrixDef_580 g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [artin_galois_le_lem_3434]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1060 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_38 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_852 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvpolyPolyMvpolyDef_266 F p.1 p.2 := by
  simp only [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem abs_ne_zero_of_mvpoly_poly_lem_10 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : PolynomialRingsNs2284 ι d} (matrix_eq_lem_588 : IsMvpolyPolyIrredNeZeroPred)
    (h𝒢 : 𝒢.IsPresentation P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0}) := by
  obtain ⟨h_step_hyp_18768, hirr, hD, -, -, witt_subspace_prop_of_mvpoly_poly_lem_138, hnum, hlift, hsep⟩ := h𝒢
  have hC := (matrix_eq_lem_588 d 𝒢.eqn 𝒢.matrix_linear_eq_lem_10600 h_step_hyp_18768 hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) p.1 p.2 / eval p.1 𝒢.matrix_linear_eq_lem_10600
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
      ψ (𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) / eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧ mvpolyPolyMvpolyDef_266 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.combinatorics_graph_eq_of_finrank_lem x, eval x 𝒢.sep), ⟨hs, witt_subspace_prop_of_mvpoly_poly_lem_138 x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_852 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem polynomial_rings_subset_lem_8 {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (coeff_ne_zero_of_val_lem : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, h_eq_hyp_3968⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => h_eq_hyp_3968 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := coeff_ne_zero_of_val_lem
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem polynomial_rings_subset_lem_38 (g M : ℕ) :
    IsMvpolyPolyIdealExistsPred84 g M ⊆ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem polynomial_rings_eq_zero_lem_434 {g M : ℕ} {T : Finset (CoreArithmeticNs3768 g M)}
    (hT : IsMvpolyPolyAbsLtPred M T) : eval 0 (mvpolyPolyProdDef_52 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvpolyPolyProdDef_52, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem polynomial_rings_le_of_mvpoly_poly_lem_192 {g M d : ℕ} (matrix_linear_mem_lem_1702 : IsMvpolyPolyExistsPred272)
    {h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    {𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) d}
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_52 g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := matrix_linear_mem_lem_1702 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem sum_eq_of_matrix_lem_182 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : CoreArithmeticNs3768 g M) {L : (matrixDef_580 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) L 0)
    (v : matrixDef_580 g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * matrixDef_464 M τ c p) := by
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_step_hyp_45128 : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * matrixDef_464 M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : matrixDef_580 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : matrixDef_580 g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : matrixDef_580 g → ℂ)) =
        fun z => matrixDef_668 M (τ + z • matrixDef_632 p) c := by
      funext z
      simp only [Function.comp, matrixSumMatrixDef_22]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [matrixDef_464, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : matrixDef_580 g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, h_step_hyp_45128]

private theorem sum_eq_lem_2456 {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_76 {g M d : ℕ} (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsMatrixNormExistsPred6)
    (h_step_hyp_5002 : IsMatrixNormExistsPred8) (h_step_hyp_35612 : MvpolyPolyIdealStruct150)
    {h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ}
    {𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) d}
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_52 g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (h_eq_hyp_6100 : ∀ y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (h_mem_hyp_2252 : ∀ y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (h_step_hyp_5298 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0)
    (h_step_hyp_9160 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → CoreArithmeticNs3768 g M, matrixDef_878 M τ z I ≠ 0)
    {x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ} (hxK : x ∈ IsMvpolyPolyIdealExistsPred84 g M)
    (hxD : eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∩ O ⊆ IsMvpolyPolyIdealExistsPred84 g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have h_step_hyp_54742 := polynomial_rings_subset_lem_38 g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ h_step_hyp_54742 hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact h_eq_hyp_6100 _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact h_mem_hyp_2252 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 g M τ hτ
  obtain ⟨ε₂, hε₂, h_step_hyp_260, h_step_hyp_13480⟩ := h_step_hyp_5002 g M τ hτ
  obtain ⟨f, hf⟩ := h_step_hyp_5298 τ hτ
  obtain ⟨K, hK⟩ := h_step_hyp_9160 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : CoreArithmeticNs3768 g M → (matrixDef_580 g → ℂ) → ℂ :=
    fun c t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c
  let F : CoreArithmeticNs3768 g M → (matrixDef_580 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => matrixDef_362 M (matrixSumMatrixDef_22 τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) →
      CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ := fun w =>
    Sum.elim (w.1.1 • matrixDef_484 M (matrixSumMatrixDef_22 τ w.2.1))
      (w.1.2 • fun c => matrixDef_362 M (matrixSumMatrixDef_22 τ w.2.1) w.2.2 c)
  have h_step_hyp_28470 : matrixSumMatrixDef_22 τ 0 = τ := by simp [matrixSumMatrixDef_22]
  have h_step_hyp_7622 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • matrixDef_484 M τ) (r • fun c => matrixDef_362 M τ z₁ c) := by
    simp only [Φ, h_step_hyp_28470]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h_step_hyp_39724 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((h_step_hyp_13480 c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have IsConvexMeasureExistsPred82 : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => matrixDef_362 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have core_arithmetic_prop_lem_2620 : HasFDerivAt (fun w : Fin g → ℂ => ((0 : matrixDef_580 g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (matrixDef_580 g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (h_step_hyp_39724 c).comp z₁ core_arithmetic_prop_lem_2620
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : matrixDef_580 g → ℂ), w)) =
        fun w => matrixDef_362 M τ w c := by
      funext w
      simp [F, h_step_hyp_28470]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using sum_eq_lem_2456
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (matrixDef_580 g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have h_step_hyp_29972 : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have h_eq_hyp_7056 : HasFDerivAt (fun w : (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((matrixDef_580 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact h_eq_hyp_7056.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ))) (h_step_hyp_39724 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [h_step_hyp_29972.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ core_arithmetic_eq_lem_15176
    have artin_galois_le_lem_3434 : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun core_arithmetic_eq_lem_15176 (Sum.inl c)
    have h_deriv_hyp_2 : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun core_arithmetic_eq_lem_15176 (Sum.inr c)
    let a : Option (matrixDef_580 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (matrixDef_580 g) =>
        t.elim (matrixDef_668 M τ (f b)) fun p => matrixDef_464 M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have h_ne_zero_hyp_2022 : θ (f b) 0 = matrixDef_668 M τ (f b) := by simp [θ, h_step_hyp_28470]
      rw [Pi.zero_apply, ← artin_galois_le_lem_3434 (f b), sum_eq_of_matrix_lem_182 (f b) (hdiff (f b)), h_ne_zero_hyp_2022, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have abs_sum_le_lem_246 : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst abs_sum_le_lem_246
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (matrixDef_362 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => matrixDef_362 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = matrixDef_362 M τ z₁ (K e) := by simp [F, h_step_hyp_28470]
      rw [Pi.zero_apply, ← h_deriv_hyp_2 (K e), IsConvexMeasureExistsPred82, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have polynomial_rings_eq_lem_496 := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun polynomial_rings_eq_lem_496 none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun polynomial_rings_eq_lem_496 (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((h_step_hyp_13480 c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : matrixDef_580 g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) := fun w hw =>
    polynomial_rings_subset_lem_38 g M ⟨matrixSumMatrixDef_22 τ w.2.1,
      h_step_hyp_260 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((matrixDef_580 g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_342, Fintype.card_fin]
    omega
  obtain ⟨O, hO, h_step_hyp_58366⟩ := h_step_hyp_35612 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [h_step_hyp_7622]; exact hxD)
  refine ⟨O, h_step_hyp_7622 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_step_hyp_58366 hy
  exact ⟨matrixSumMatrixDef_22 τ w.2.1,
    h_step_hyp_260 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem polynomial_rings_eq_lem_5080 : IsPolynomialRingsEqPred216 := by
  intro hprime matrix_linear_mem_lem_1702 h_step_hyp_5298 h_step_hyp_9160 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_5002 hclosed h_eq_hyp_446 h_cont_eq_hyp matrix_eq_lem_588 h_step_hyp_35612 g
  obtain ⟨M₁, hM₁, h_step_hyp_12086⟩ := h_step_hyp_5298 g
  obtain ⟨M₂, hM₂, h_step_hyp_51002⟩ := h_step_hyp_9160 g
  obtain ⟨M₃, h_eq_hyp_1848, h_subset_hyp_6⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_eq_hyp_1848,
    fun M hM hdvd x hx hχ h_step_hyp_7254 => ?_⟩
  have h_dvd_hyp_230 : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have h_dvd_hyp_262 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have h_dvd_hyp_140 : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, h_step_hyp_20156⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := h_step_hyp_7254
  have hP := hprime g M
  have heval : ∀ y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ,
      eval y (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (mvpolyPolyProdDef_52 T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have h_mem_hyp_10 : rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c₀) ∉ mvpolyPolyIdealDef_52 g M :=
    fun hmem => mul_ne_zero h_step_hyp_20156 hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_eq_hyp_446 _ (mvpolyPolyIdealDef_52 g M) hP _ h_mem_hyp_10
  have h_eq_hyp_6100 : ∀ y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ,
      eval y (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, polynomial_rings_eq_zero_lem_434 hT, zero_mul]
  have h_mem_hyp_2252 : ∀ y : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ,
      eval y (rename Sum.inl (mvpolyPolyProdDef_52 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have h_eq_hyp_8676 : zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∩ {y | eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} ⊆
      IsMvpolyPolyIdealExistsPred84 g M := by
    refine polynomial_rings_subset_lem_8 (abs_ne_zero_of_mvpoly_poly_lem_10 matrix_eq_lem_588 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_mem_hyp_2138⟩, h_step_hyp_17542⟩
      obtain ⟨O, hO, h_eq_hyp_3968⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_76 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_5002 h_step_hyp_35612 h𝒢 (polynomial_rings_le_of_mvpoly_poly_lem_192 matrix_linear_mem_lem_1702 h𝒢)
        h_eq_hyp_6100 h_mem_hyp_2252 (h_step_hyp_12086 M hM h_dvd_hyp_230) (h_step_hyp_51002 M hM h_dvd_hyp_262) h_step_hyp_17542 h_mem_hyp_2138
      exact ⟨O, hO, fun z hz => h_eq_hyp_3968 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨h_step_hyp_43908, h_mem_hyp_2138⟩, h_step_hyp_27478⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y h_step_hyp_43908 h_mem_hyp_2138).1
      rw [heval] at hyh
      exact h_subset_hyp_6 M hM h_dvd_hyp_140 y h_step_hyp_27478 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have coeff_ne_zero_of_val_lem : aeval 𝒢.coord 𝒢.matrix_linear_eq_lem_10600 ∉ mvpolyPolyIdealDef_52 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [mvpolyPolyIdealDef_52, mem_vanishingIdeal_iff, not_forall] at coeff_ne_zero_of_val_lem
      obtain ⟨y, h_step_hyp_17542, hy⟩ := coeff_ne_zero_of_val_lem
      refine ⟨y, ⟨polynomial_rings_subset_lem_38 g M h_step_hyp_17542, ?_⟩, h_step_hyp_17542⟩
      intro h0
      apply hy
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1060, polynomial_rings_eq_of_mvpoly_poly_lem_38]
      exact h0
  exact h_subset_hyp_6 M hM h_dvd_hyp_140 x (closure_mono h_eq_hyp_8676 (h_cont_eq_hyp _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, h_step_hyp_20156⟩
    ⟨c₀, hc₀⟩

end Arithmetic2.AbelianHeights
