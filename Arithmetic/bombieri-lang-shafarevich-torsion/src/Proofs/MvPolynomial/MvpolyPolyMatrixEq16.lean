module
public import Proofs.MvPolynomial.MvpolyMatrixDet27

public import Proofs.MvPolynomial.MvpolyMatrixDet71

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

private theorem complex_subset_lem_4 (g M : ℕ) :
    matrixComplexDef_108 g M ⊆ zeroLocus ℂ (mvpolyIdealComplexDef_29 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem eval_eq_zero_of_finset_lem {g M : ℕ} {T : Finset (aux_sym_10374 g M)}
    (hT : finsetDef_323 M T) : eval 0 (mvpolyComplexFinsetDef_19 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [mvpolyComplexFinsetDef_19, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem le_of_mvpoly_complex_lem_13 {g M d : ℕ} (aux_sym_6778 : mvpolyComplexAevalDef_12)
    {h : MvPolynomial (aux_sym_10374 g M) ℂ} {𝒢 : AuxNs6719 (aux_sym_10374 g M) d}
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_29 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := aux_sym_6778 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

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

private theorem complex_nhds_mem_of_mvpoly_lem_2 {g M d : ℕ} (aux_sym_4595 : matrixComplexDistDef_4)
    (h_step_31414 : mvpolyFinrankIdealDef_4) {h : MvPolynomial (aux_sym_10374 g M) ℂ}
    {𝒢 : AuxNs6719 (aux_sym_10374 g M) d} (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_29 g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (h_step_4656 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0)
    {x : aux_sym_10374 g M → ℂ} (hxK : x ∈ matrixComplexDef_108 g M)
    (hxD : eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (mvpolyIdealComplexDef_29 g M) ∩ O ⊆ matrixComplexDef_108 g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have h_step_48475 := complex_subset_lem_4 g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ h_step_48475 hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, h_step_206, hsmooth⟩ := aux_sym_4595 g M τ hτ
  obtain ⟨f, hf⟩ := h_step_4656 τ hτ
  let θ : aux_sym_10374 g M → (auxDef_8359 g → ℂ) → ℂ :=
    fun c t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c
  let Φ : ℂ × (auxDef_8359 g → ℂ) → aux_sym_10374 g M → ℂ := fun w c => w.1 * θ c w.2
  have h_step_25172 : matrixComplexSumDef_16 τ 0 = τ := by simp [matrixComplexSumDef_16]
  have hΦ : ∀ w, Φ w = w.1 • aux_sym_5297 M (matrixComplexSumDef_16 τ w.2) := fun w => rfl
  have h_step_6692 : Φ (s, 0) = s • aux_sym_5297 M τ := by rw [hΦ, h_step_25172]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h_step_39849 : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : auxDef_8359 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : auxDef_8359 g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : auxDef_8359 g → ℂ)) =
        fun z => matrixComplexDef_138 M (τ + z • matrixComplexDef_129 p) c := by
      funext z
      simp only [Function.comp, θ, matrixComplexSumDef_16]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [matrixComplexDerivDef_16, hc.deriv]
    field_simp
  have hD : ∀ c (v : auxDef_8359 g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : auxDef_8359 g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, h_step_39849]
  have h_step_26462 : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (auxDef_8359 g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (auxDef_8359 g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (auxDef_8359 g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (auxDef_8359 g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (auxDef_8359 g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (auxDef_8359 g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [h_step_26462.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ aux_sym_6589
    have aux_sym_10077 : ∀ c, s * fderiv ℂ (θ c) 0 v + matrixComplexDef_138 M τ c * μ = 0 := fun c => by
      have := congrFun aux_sym_6589 c
      simpa [θ, h_step_25172] using this
    let u : Option (auxDef_8359 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (auxDef_8359 g) =>
        t.elim (matrixComplexDef_138 M τ (f a)) fun p => matrixComplexDerivDef_16 M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← aux_sym_10077 (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have aux_sym_10642 : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, aux_sym_10642]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : auxDef_8359 g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (mvpolyIdealComplexDef_29 g M) := fun w hw =>
    complex_subset_lem_4 g M
      ⟨matrixComplexSumDef_16 τ w.2, h_step_206 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (auxDef_8359 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_98]
    omega
  obtain ⟨O, hO, h_step_51658⟩ := h_step_31414 _ _ h d 𝒢 h𝒢 (ℂ × (auxDef_8359 g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [h_step_6692]; exact hxD)
  refine ⟨O, h_step_6692 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := h_step_51658 hy
  exact ⟨matrixComplexSumDef_16 τ w.2, h_step_206 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem aux_lem_4746 : AuxNs6654.auxDef_7903 := by
  intro L₁ L₂ hprime aux_sym_6778 h_step_4656 aux_sym_4595 hclosed h_step_2856 h_step_39047 aux_sym_2239 h_step_31414 g
  obtain ⟨hM₁, h_step_10647⟩ := h_step_4656 g
  obtain ⟨hM₂, h_step_1362⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ h_step_10647 ⊢
  generalize L₂ g = M₂ at hM₂ h_step_1362 ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have h_step_48753 : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have h_step_55673 : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, h_step_17829⟩ := hχ
  have hP := hprime g M
  have h_step_150 : mvpolyComplexFinsetDef_19 T ∉ mvpolyIdealComplexDef_29 g M := fun hmem => h_step_17829 (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := h_step_2856 _ (mvpolyIdealComplexDef_29 g M) hP (mvpolyComplexFinsetDef_19 T) h_step_150
  have h_step_49586 : zeroLocus ℂ (mvpolyIdealComplexDef_29 g M) ∩ {y | eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0} ⊆
      matrixComplexDef_108 g M := by
    refine subset_of_nhds_lem (complex_eval_ne_zero_of_mvpoly_lem_3 aux_sym_2239 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, h_step_27721⟩, h_step_15471⟩
      obtain ⟨O, hO, h_step_22432⟩ := complex_nhds_mem_of_mvpoly_lem_2 aux_sym_4595 h_step_31414 h𝒢 (le_of_mvpoly_complex_lem_13 aux_sym_6778 h𝒢)
        (eval_eq_zero_of_finset_lem hT) (h_step_10647 M hM h_step_48753) h_step_15471 h_step_27721
      exact ⟨O, hO, fun z hz => h_step_22432 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨h_step_38787, h_step_27721⟩, h_step_24299⟩
      exact h_step_1362 M hM h_step_55673 y h_step_24299 ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y h_step_38787 h_step_27721).1⟩
    · have aux_sym_8036 : aeval 𝒢.coord 𝒢.aux_sym_8326 ∉ mvpolyIdealComplexDef_29 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [mvpolyIdealComplexDef_29, mem_vanishingIdeal_iff, not_forall] at aux_sym_8036
      obtain ⟨y, h_step_15471, hy⟩ := aux_sym_8036
      refine ⟨y, ⟨complex_subset_lem_4 g M h_step_15471, ?_⟩, h_step_15471⟩
      intro h0
      apply hy
      rw [aeval_eval_eq_of_mvpoly_lem_62, aeval_eval_eq_of_mvpoly_lem_3]
      exact h0
  exact h_step_1362 M hM h_step_55673 x (closure_mono h_step_49586 (h_step_39047 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, h_step_17829⟩

end aux_sym_5167.aux_sym_6953
