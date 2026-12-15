module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd

public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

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

private theorem polynomial_rings_subset_lem_50 (g M : ℕ) :
    IsMvpolyPolyIdealExistsPred106 g M ⊆ zeroLocus ℂ (mvpolyPolyIdealDef_102 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem polynomial_rings_eq_zero_lem_434 {g M : ℕ} {T : Finset (CoreArithmeticNs3768 g M)}
    (hT : IsMvpolyPolyAbsLtPred M T) : eval 0 (mvpolyPolyProdDef_52 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvpolyPolyProdDef_52, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem polynomial_rings_le_of_mvpoly_poly_lem_192 {g M d : ℕ} (matrix_linear_mem_lem_1702 : IsMvpolyPolyExistsPred196)
    {h : MvPolynomial (CoreArithmeticNs3768 g M) ℂ} {𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M) d}
    (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_102 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := matrix_linear_mem_lem_1702 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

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

private theorem polynomial_rings_exists_of_mvpoly_poly_lem_50 {g M d : ℕ} (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsMatrixNormExistsPred6)
    (h_step_hyp_35612 : MvpolyPolyIdealStruct150) {h : MvPolynomial (CoreArithmeticNs3768 g M) ℂ}
    {𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M) d} (h𝒢 : 𝒢.IsPresentation (mvpolyPolyIdealDef_102 g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (h_step_hyp_5298 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0)
    {x : CoreArithmeticNs3768 g M → ℂ} (hxK : x ∈ IsMvpolyPolyIdealExistsPred106 g M)
    (hxD : eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (mvpolyPolyIdealDef_102 g M) ∩ O ⊆ IsMvpolyPolyIdealExistsPred106 g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have h_step_hyp_54742 := polynomial_rings_subset_lem_50 g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ h_step_hyp_54742 hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, h_step_hyp_260, hsmooth⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_560 g M τ hτ
  obtain ⟨f, hf⟩ := h_step_hyp_5298 τ hτ
  let θ : CoreArithmeticNs3768 g M → (matrixDef_580 g → ℂ) → ℂ :=
    fun c t => matrixDef_668 M (matrixSumMatrixDef_22 τ t) c
  let Φ : ℂ × (matrixDef_580 g → ℂ) → CoreArithmeticNs3768 g M → ℂ := fun w c => w.1 * θ c w.2
  have h_step_hyp_28470 : matrixSumMatrixDef_22 τ 0 = τ := by simp [matrixSumMatrixDef_22]
  have hΦ : ∀ w, Φ w = w.1 • matrixDef_484 M (matrixSumMatrixDef_22 τ w.2) := fun w => rfl
  have h_step_hyp_7622 : Φ (s, 0) = s • matrixDef_484 M τ := by rw [hΦ, h_step_hyp_28470]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have h_ne_zero_hyp_818 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_step_hyp_45128 : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * matrixDef_464 M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : matrixDef_580 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : matrixDef_580 g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : matrixDef_580 g → ℂ)) =
        fun z => matrixDef_668 M (τ + z • matrixDef_632 p) c := by
      funext z
      simp only [Function.comp, θ, matrixSumMatrixDef_22]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [matrixDef_464, hc.deriv]
    field_simp
  have hD : ∀ c (v : matrixDef_580 g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * matrixDef_464 M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : matrixDef_580 g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, h_step_hyp_45128]
  have h_step_hyp_29972 : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (matrixDef_580 g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (matrixDef_580 g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (matrixDef_580 g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (matrixDef_580 g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (matrixDef_580 g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (matrixDef_580 g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [h_step_hyp_29972.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ core_arithmetic_eq_lem_15176
    have artin_galois_le_lem_3434 : ∀ c, s * fderiv ℂ (θ c) 0 v + matrixDef_668 M τ c * μ = 0 := fun c => by
      have := congrFun core_arithmetic_eq_lem_15176 c
      simpa [θ, h_step_hyp_28470] using this
    let u : Option (matrixDef_580 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (matrixDef_580 g) =>
        t.elim (matrixDef_668 M τ (f a)) fun p => matrixDef_464 M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← artin_galois_le_lem_3434 (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have abs_sum_le_lem_246 : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, abs_sum_le_lem_246]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : matrixDef_580 g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (mvpolyPolyIdealDef_102 g M) := fun w hw =>
    polynomial_rings_subset_lem_50 g M
      ⟨matrixSumMatrixDef_22 τ w.2, h_step_hyp_260 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (matrixDef_580 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_342]
    omega
  obtain ⟨O, hO, h_step_hyp_58366⟩ := h_step_hyp_35612 _ _ h d 𝒢 h𝒢 (ℂ × (matrixDef_580 g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [h_step_hyp_7622]; exact hxD)
  refine ⟨O, h_step_hyp_7622 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_step_hyp_58366 hy
  exact ⟨matrixSumMatrixDef_22 τ w.2, h_step_hyp_260 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem polynomial_rings_eq_lem_990 : CoreArithmeticNs3868.IsMatrixLinearEqPred1094 := by
  intro L₁ L₂ hprime matrix_linear_mem_lem_1702 h_step_hyp_5298 polynomial_rings_eq_of_mvpoly_poly_lem_560 hclosed h_eq_hyp_446 h_cont_eq_hyp matrix_eq_lem_588 h_step_hyp_35612 g
  obtain ⟨hM₁, h_step_hyp_12086⟩ := h_step_hyp_5298 g
  obtain ⟨hM₂, h_subset_hyp_6⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ h_step_hyp_12086 ⊢
  generalize L₂ g = M₂ at hM₂ h_subset_hyp_6 ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have h_dvd_hyp_230 : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have h_dvd_hyp_262 : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, h_step_hyp_20156⟩ := hχ
  have hP := hprime g M
  have h_mem_hyp_10 : mvpolyPolyProdDef_52 T ∉ mvpolyPolyIdealDef_102 g M := fun hmem => h_step_hyp_20156 (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_eq_hyp_446 _ (mvpolyPolyIdealDef_102 g M) hP (mvpolyPolyProdDef_52 T) h_mem_hyp_10
  have h_eq_hyp_8676 : zeroLocus ℂ (mvpolyPolyIdealDef_102 g M) ∩ {y | eval (𝒢.combinatorics_graph_eq_of_finrank_lem y) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} ⊆
      IsMvpolyPolyIdealExistsPred106 g M := by
    refine polynomial_rings_subset_lem_8 (abs_ne_zero_of_mvpoly_poly_lem_10 matrix_eq_lem_588 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_mem_hyp_2138⟩, h_step_hyp_17542⟩
      obtain ⟨O, hO, h_eq_hyp_3968⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_50 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_35612 h𝒢 (polynomial_rings_le_of_mvpoly_poly_lem_192 matrix_linear_mem_lem_1702 h𝒢)
        (polynomial_rings_eq_zero_lem_434 hT) (h_step_hyp_12086 M hM h_dvd_hyp_230) h_step_hyp_17542 h_mem_hyp_2138
      exact ⟨O, hO, fun z hz => h_eq_hyp_3968 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨h_step_hyp_43908, h_mem_hyp_2138⟩, h_step_hyp_27478⟩
      exact h_subset_hyp_6 M hM h_dvd_hyp_262 y h_step_hyp_27478 ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y h_step_hyp_43908 h_mem_hyp_2138).1⟩
    · have coeff_ne_zero_of_val_lem : aeval 𝒢.coord 𝒢.matrix_linear_eq_lem_10600 ∉ mvpolyPolyIdealDef_102 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [mvpolyPolyIdealDef_102, mem_vanishingIdeal_iff, not_forall] at coeff_ne_zero_of_val_lem
      obtain ⟨y, h_step_hyp_17542, hy⟩ := coeff_ne_zero_of_val_lem
      refine ⟨y, ⟨polynomial_rings_subset_lem_50 g M h_step_hyp_17542, ?_⟩, h_step_hyp_17542⟩
      intro h0
      apply hy
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1060, polynomial_rings_eq_of_mvpoly_poly_lem_38]
      exact h0
  exact h_subset_hyp_6 M hM h_dvd_hyp_262 x (closure_mono h_eq_hyp_8676 (h_cont_eq_hyp _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, h_step_hyp_20156⟩

end Arithmetic2.AbelianHeights
