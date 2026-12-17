module

public import Proofs.MvPolynomial.MvpolyMatrixDet47

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

private theorem card_eq_lem_98 (g : ℕ) : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  have aux_sym_10077 : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (auxDef_8359 g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [aux_sym_10077]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem aeval_eval_eq_of_mvpoly_lem_62 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem aeval_eval_eq_of_mvpoly_lem_3 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem continuous_of_mvpoly_lem_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2 := by
  simp only [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem complex_eval_ne_zero_of_mvpoly_lem_3 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : AuxNs6719 ι d} (aux_sym_2239 : mvpolyPolyComplexDef_28)
    (h𝒢 : 𝒢.aux_decl_163 P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0}) := by
  obtain ⟨h_step_16576, hirr, hD, -, -, aux_sym_5102, hnum, hlift, hsep⟩ := h𝒢
  have hC := (aux_sym_2239 d 𝒢.eqn 𝒢.aux_sym_8326 h_step_16576 hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => auxDef_8561 (𝒢.aux_sym_1845 i) p.1 p.2 / eval p.1 𝒢.aux_sym_8326
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 →
      ψ (𝒢.aux_sym_313 x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 x) (eval x 𝒢.sep) / eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.aux_sym_8326 ≠ 0 ∧ auxDef_8561 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.aux_sym_313 x, eval x 𝒢.sep), ⟨hs, aux_sym_5102 x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (continuous_of_mvpoly_lem_2 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem subset_of_nhds_lem {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (aux_sym_8036 : (W ∩ K).Nonempty) : W ⊆ K := by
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
      obtain ⟨O, hO, h_step_22432⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => h_step_22432 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := aux_sym_8036
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem complex_subset_lem_2 (g M : ℕ) :
    matrixComplexDef_86 g M ⊆ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_eq_zero_of_finset_lem {g M : ℕ} {T : Finset (aux_sym_10374 g M)}
    (hT : finsetDef_323 M T) : eval 0 (mvpolyComplexFinsetDef_19 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem le_of_mvpoly_complex_lem_13 {g M d : ℕ} (aux_sym_6778 : mvpolyComplexAevalDef_15)
    {h : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    {𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ aux_sym_10374 g M) d}
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_17 g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := aux_sym_6778 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem sum_eq_of_matrix_complex_lem_18 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : aux_sym_10374 g M) {L : (auxDef_8359 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) L 0)
    (v : auxDef_8359 g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p) := by
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_step_39849 : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : auxDef_8359 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : auxDef_8359 g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : auxDef_8359 g → ℂ)) =
        fun z => matrixComplexDef_138 M (τ + z • matrixComplexDef_129 p) c := by
      funext z
      simp only [Function.comp, matrixComplexSumDef_16]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [matrixComplexDerivDef_16, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : auxDef_8359 g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, h_step_39849]

private theorem sum_eq_of_complex_lem_84 {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem complex_nhds_mem_of_mvpoly_lem {g M d : ℕ} (aux_sym_4595 : matrixComplexDistDef_4)
    (h_step_4411 : matrixComplexDistDef_5) (h_step_31414 : mvpolyFinrankIdealDef_4)
    {h : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ}
    {𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ aux_sym_10374 g M) d}
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_17 g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (h_step_35130 : ∀ y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (h_step_29447 : ∀ y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (h_step_4656 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0)
    (h_step_8055 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → aux_sym_10374 g M, matrixDetComplexDef_71 M τ z I ≠ 0)
    {x : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ} (hxK : x ∈ matrixComplexDef_86 g M)
    (hxD : eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∩ O ⊆ matrixComplexDef_86 g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have h_step_48475 := complex_subset_lem_2 g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ h_step_48475 hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact h_step_35130 _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact h_step_29447 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := aux_sym_4595 g M τ hτ
  obtain ⟨ε₂, hε₂, h_step_206, h_step_11875⟩ := h_step_4411 g M τ hτ
  obtain ⟨f, hf⟩ := h_step_4656 τ hτ
  obtain ⟨K, hK⟩ := h_step_8055 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : aux_sym_10374 g M → (auxDef_8359 g → ℂ) → ℂ :=
    fun c t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c
  let F : aux_sym_10374 g M → (auxDef_8359 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => aux_sym_3667 M (matrixComplexSumDef_16 τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) →
      aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ := fun w =>
    Sum.elim (w.1.1 • aux_sym_5297 M (matrixComplexSumDef_16 τ w.2.1))
      (w.1.2 • fun c => aux_sym_3667 M (matrixComplexSumDef_16 τ w.2.1) w.2.2 c)
  have h_step_25172 : matrixComplexSumDef_16 τ 0 = τ := by simp [matrixComplexSumDef_16]
  have h_step_6692 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • aux_sym_5297 M τ) (r • fun c => aux_sym_3667 M τ z₁ c) := by
    simp only [Φ, h_step_25172]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h_step_35069 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((h_step_11875 c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have aux_sym_5944 : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => aux_sym_3667 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have aux_sym_7472 : HasFDerivAt (fun w : Fin g → ℂ => ((0 : auxDef_8359 g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (auxDef_8359 g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (h_step_35069 c).comp z₁ aux_sym_7472
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : auxDef_8359 g → ℂ), w)) =
        fun w => aux_sym_3667 M τ w c := by
      funext w
      simp [F, h_step_25172]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using sum_eq_of_complex_lem_84
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (auxDef_8359 g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have h_step_26462 : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have h_step_40546 : HasFDerivAt (fun w : (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((auxDef_8359 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact h_step_40546.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ))) (h_step_35069 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [h_step_26462.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ aux_sym_6589
    have aux_sym_10077 : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun aux_sym_6589 (Sum.inl c)
    have h_step_10006 : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun aux_sym_6589 (Sum.inr c)
    let a : Option (auxDef_8359 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (auxDef_8359 g) =>
        t.elim (matrixComplexDef_138 M τ (f b)) fun p => matrixComplexDerivDef_16 M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have h_step_54337 : θ (f b) 0 = matrixComplexDef_138 M τ (f b) := by simp [θ, h_step_25172]
      rw [Pi.zero_apply, ← aux_sym_10077 (f b), sum_eq_of_matrix_complex_lem_18 (f b) (hdiff (f b)), h_step_54337, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have aux_sym_10642 : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst aux_sym_10642
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (aux_sym_3667 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => aux_sym_3667 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = aux_sym_3667 M τ z₁ (K e) := by simp [F, h_step_25172]
      rw [Pi.zero_apply, ← h_step_10006 (K e), aux_sym_5944, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have aux_sym_989 := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun aux_sym_989 none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun aux_sym_989 (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((h_step_11875 c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : auxDef_8359 g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) := fun w hw =>
    complex_subset_lem_2 g M ⟨matrixComplexSumDef_16 τ w.2.1,
      h_step_206 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((auxDef_8359 g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_98, Fintype.card_fin]
    omega
  obtain ⟨O, hO, h_step_51658⟩ := h_step_31414 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [h_step_6692]; exact hxD)
  refine ⟨O, h_step_6692 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_step_51658 hy
  exact ⟨matrixComplexSumDef_16 τ w.2.1,
    h_step_206 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem aux_lem_22800 : auxDef_2264 := by
  intro hprime aux_sym_6778 h_step_4656 h_step_8055 aux_sym_4595 h_step_4411 hclosed h_step_2856 h_step_39047 aux_sym_2239 h_step_31414 g
  obtain ⟨M₁, hM₁, h_step_10647⟩ := h_step_4656 g
  obtain ⟨M₂, hM₂, h_step_45162⟩ := h_step_8055 g
  obtain ⟨M₃, h_step_10582, h_step_1362⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) h_step_10582,
    fun M hM hdvd x hx hχ h_step_6366 => ?_⟩
  have h_step_48753 : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have h_step_55673 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have h_step_32946 : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, h_step_17829⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := h_step_6366
  have hP := hprime g M
  have heval : ∀ y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ,
      eval y (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have h_step_150 : rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c₀) ∉ mvpolyIdealComplexDef_17 g M :=
    fun hmem => mul_ne_zero h_step_17829 hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_step_2856 _ (mvpolyIdealComplexDef_17 g M) hP _ h_step_150
  have h_step_35130 : ∀ y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ,
      eval y (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, eval_eq_zero_of_finset_lem hT, zero_mul]
  have h_step_29447 : ∀ y : aux_sym_10374 g M ⊕ aux_sym_10374 g M → ℂ,
      eval y (rename Sum.inl (mvpolyComplexFinsetDef_19 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have h_step_49586 : zeroLocus ℂ (mvpolyIdealComplexDef_17 g M) ∩ {y | eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0} ⊆
      matrixComplexDef_86 g M := by
    refine subset_of_nhds_lem (complex_eval_ne_zero_of_mvpoly_lem_3 aux_sym_2239 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_step_27721⟩, h_step_15471⟩
      obtain ⟨O, hO, h_step_22432⟩ := complex_nhds_mem_of_mvpoly_lem aux_sym_4595 h_step_4411 h_step_31414 h𝒢 (le_of_mvpoly_complex_lem_13 aux_sym_6778 h𝒢)
        h_step_35130 h_step_29447 (h_step_10647 M hM h_step_48753) (h_step_45162 M hM h_step_55673) h_step_15471 h_step_27721
      exact ⟨O, hO, fun z hz => h_step_22432 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨h_step_38787, h_step_27721⟩, h_step_24299⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y h_step_38787 h_step_27721).1
      rw [heval] at hyh
      exact h_step_1362 M hM h_step_32946 y h_step_24299 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have aux_sym_8036 : aeval 𝒢.coord 𝒢.aux_sym_8326 ∉ mvpolyIdealComplexDef_17 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [mvpolyIdealComplexDef_17, mem_vanishingIdeal_iff, not_forall] at aux_sym_8036
      obtain ⟨y, h_step_15471, hy⟩ := aux_sym_8036
      refine ⟨y, ⟨complex_subset_lem_2 g M h_step_15471, ?_⟩, h_step_15471⟩
      intro h0
      apply hy
      rw [aeval_eval_eq_of_mvpoly_lem_62, aeval_eval_eq_of_mvpoly_lem_3]
      exact h0
  exact h_step_1362 M hM h_step_32946 x (closure_mono h_step_49586 (h_step_39047 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, h_step_17829⟩
    ⟨c₀, hc₀⟩

end aux_sym_5167.aux_sym_6953
