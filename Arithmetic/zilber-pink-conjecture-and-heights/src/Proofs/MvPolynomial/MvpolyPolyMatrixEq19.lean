module

public import Proofs.MvPolynomial.MvpolyMatrixIdeal18

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial Topology

variable {g : ℕ}

private theorem card_eq_lem_98 (g : ℕ) : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv : Sym2 (Fin g) ≃ {p : Fin g × Fin g // p.1 ≤ p.2}),
    Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem eq_of_matrix_complex_lem_62 (τ : Matrix (Fin g) (Fin g) ℂ) : matrixComplexSumDef_16 τ 0 = τ := by
  simp [matrixComplexSumDef_16]

private theorem continuous_of_mvpoly_lem_2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => auxDef_8561 F p.1 p.2 := by
  simp only [auxDef_8561, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem nonempty_of_finset_lem_5 {M : ℕ} {T : Finset (aux_sym_10374 g M)}
    (hT : finsetDef_323 M T) : T.Nonempty := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn
    (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun _ => by simp)
  exact ⟨c, hc⟩

private theorem complex_subset_lem_3 (g M : ℕ) :
    matrixComplexDef_120 g M ⊆ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem aeval_eval_eq_of_mvpoly_lem_62 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p :=
  rfl

private theorem aeval_eval_eq_of_mvpoly_lem_29 {ι : Type} {d : ℕ} (𝒢 : AuxNs6719 ι d) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval 𝒢.coord R) = eval (𝒢.aux_sym_313 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]; rfl

private def matrixComplexDef_64 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : ℂ × (auxDef_8359 g → ℂ)) : aux_sym_10374 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => w.1 * matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.2) c)
    (fun f => w.1 ^ auxDef_4242 g * auxDef_8630 M (matrixComplexSumDef_16 τ w.2) f)

private theorem eq_of_matrix_complex_lem_3 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {c : aux_sym_10374 g M}
    {L : (auxDef_8359 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) L 0) (p : auxDef_8359 g) :
    L (Pi.single p 1) = 2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p := by
  have h_step_39849 : (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 p) c) =
      (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) ∘
        fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ) := by
    funext t
    simp [matrixComplexSumDef_16, Pi.single_apply, ite_smul]
  have h1 : HasDerivAt (fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ))
      (Pi.single p 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p 1 : auxDef_8359 g → ℂ)
  have h2 : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) L
      ((fun t : ℂ => t • (Pi.single p 1 : auxDef_8359 g → ℂ)) 0) := by
    simpa using hL
  have hd := h2.comp_hasDerivAt (0 : ℂ) h1
  rw [← h_step_39849] at hd
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [matrixComplexDerivDef_16, hd.deriv, mul_div_cancel₀ _ h_step_23083]

private theorem complex_deriv_of_matrix_lem_12 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {c : aux_sym_10374 g M}
    (hθ : DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0)
    (v : auxDef_8359 g → ℂ) :
    fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← eq_of_matrix_complex_lem_3 hθ.hasFDerivAt p, ← smul_eq_mul, ← map_smul]
  congr 1
  ext q
  by_cases h : q = p
  · subst h; simp
  · simp [h]

private theorem complex_deriv_injective_of_matrix_lem_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {s : ℂ} (hs : s ≠ 0) {f : Frame g M} (hf : auxDef_8630 M τ f ≠ 0)
    (hθ : ∀ c, DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0)
    (hΦ : DifferentiableAt ℂ (matrixComplexDef_64 M τ) (s, 0)) :
    Function.Injective (fderiv ℂ (matrixComplexDef_64 M τ) (s, 0)) := by
  set L := fderiv ℂ (matrixComplexDef_64 M τ) (s, 0)
  have hcomp : ∀ (c : aux_sym_10374 g M) (u : ℂ × (auxDef_8359 g → ℂ)),
      L u (Sum.inl c) = s * ∑ p, u.2 p * (2 * Real.pi * I * matrixComplexDerivDef_16 M τ c p) +
        matrixComplexDef_138 M τ c * u.1 := by
    intro c u
    have h1 : HasFDerivAt (fun w : ℂ × (auxDef_8359 g → ℂ) =>
        w.1 * matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.2) c)
        ((ContinuousLinearMap.proj (Sum.inl c)).comp L) (s, 0) :=
      hasFDerivAt_pi'.1 hΦ.hasFDerivAt (Sum.inl c)
    have hd : HasFDerivAt (fun w : ℂ × (auxDef_8359 g → ℂ) =>
        matrixComplexDef_138 M (matrixComplexSumDef_16 τ w.2) c)
        ((fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0).comp
          (ContinuousLinearMap.snd ℂ ℂ (auxDef_8359 g → ℂ))) (s, 0) :=
      by
        have hsnd : HasFDerivAt (Prod.snd : ℂ × (auxDef_8359 g → ℂ) → auxDef_8359 g → ℂ)
            (ContinuousLinearMap.snd ℂ ℂ (auxDef_8359 g → ℂ)) (s, 0) := hasFDerivAt_snd
        have h_step_23956 : HasFDerivAt (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c)
            (fderiv ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0)
            (Prod.snd ((s, 0) : ℂ × (auxDef_8359 g → ℂ))) := (hθ c).hasFDerivAt
        exact h_step_23956.comp _ hsnd
    have h2 := (hasFDerivAt_fst (p := ((s, 0) : ℂ × (auxDef_8359 g → ℂ)))).mul hd
    have h3 := congrArg (fun A => A u) (h1.unique h2)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_eq_mul, eq_of_matrix_complex_lem_62] at h3
    rw [h3, complex_deriv_of_matrix_lem_12 (hθ c)]
  have h_step_23083 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
  set w : Option (auxDef_8359 g) → ℂ := fun t => t.elim u.1 fun p => s * (2 * Real.pi * I) * u.2 p
  have aux_sym_6395 : (Matrix.of fun a t : Option (auxDef_8359 g) =>
      t.elim (matrixComplexDef_138 M τ (f a)) fun p => matrixComplexDerivDef_16 M τ (f a) p).det ≠ 0 := hf
  have h_step_4910 : (Matrix.of fun a t : Option (auxDef_8359 g) =>
      t.elim (matrixComplexDef_138 M τ (f a)) fun p => matrixComplexDerivDef_16 M τ (f a) p) *ᵥ w = 0 := by
    funext a
    have h := hcomp (f a) u
    rw [hu] at h
    have hsum : ∑ p, matrixComplexDerivDef_16 M τ (f a) p * (s * (2 * Real.pi * I) * u.2 p) =
        s * ∑ p, u.2 p * (2 * Real.pi * I * matrixComplexDerivDef_16 M τ (f a) p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    simp only [mulVec, dotProduct, Fintype.sum_option, of_apply, Option.elim, w, Pi.zero_apply]
      at h ⊢
    linear_combination -h + hsum
  have hw := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 h_step_4910
  refine Prod.ext (congrFun hw none) (funext fun p => ?_)
  have hp : s * (2 * Real.pi * I) * u.2 p = 0 := congrFun hw (some p)
  exact (mul_eq_zero.1 hp).resolve_left (mul_ne_zero hs h_step_23083)

private theorem complex_nhds_mem_of_matrix_lem {M : ℕ}
    (h_step_41361 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0)
    (hθ : matrixComplexDistDef_4) (hW : matrixComplexDistDef_3) (h_step_877 : mvpolyFinrankIdealDef_4)
    {T : Finset (aux_sym_10374 g M)} (hT : finsetDef_323 M T) {d : ℕ}
    (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_25 g M) (rename Sum.inl (mvpolyComplexFinsetDef_19 T)))
    (hd : d ≤ g * (g + 1) / 2 + 1) {y : aux_sym_10374 g M ⊕ Frame g M → ℂ}
    (hy : y ∈ matrixComplexDef_120 g M) (hD : eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0) :
    ∃ O ∈ 𝓝 y, zeroLocus ℂ (mvpolyIdealComplexDef_25 g M) ∩ O ⊆ matrixComplexDef_120 g M := by
  have hy0 := complex_subset_lem_3 g M hy
  have hh := (h𝒢.2.2.2.2.2.2.1 y hy0 hD).1
  obtain ⟨τ, hτ, s, rfl⟩ := hy
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := nonempty_of_finset_lem_5 hT
    apply hh
    rw [eval_rename, mvpolyComplexFinsetDef_19, map_prod]
    exact Finset.prod_eq_zero hc (by simp)
  obtain ⟨ε₁, hε₁, hS₁, hC₁⟩ := hθ g M τ hτ
  obtain ⟨ε₂, hε₂, -, hC₂⟩ := hW g M τ hτ
  obtain ⟨f, hf⟩ := h_step_41361 τ hτ
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  set V : Set (ℂ × (auxDef_8359 g → ℂ)) := Set.univ ×ˢ Metric.ball 0 ε
  have hV : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hw₀ : ((s, 0) : ℂ × (auxDef_8359 g → ℂ)) ∈ V := ⟨trivial, Metric.mem_ball_self hε⟩
  have hV₁ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε₁ :=
    fun w hw => Metric.ball_subset_ball (min_le_left _ _) hw.2
  have hV₂ : ∀ w ∈ V, w.2 ∈ Metric.ball (0 : auxDef_8359 g → ℂ) ε₂ :=
    fun w hw => Metric.ball_subset_ball (min_le_right _ _) hw.2
  have hcone : ∀ w ∈ V, matrixComplexDef_64 M τ w ∈ matrixComplexDef_120 g M :=
    fun w hw => ⟨_, hS₁ w.2 (mem_ball_zero_iff.1 (hV₁ w hw)), w.1, rfl⟩
  have hsmooth : ContDiffOn ℂ 1 (matrixComplexDef_64 M τ) V := by
    refine contDiffOn_pi.2 fun i => ?_
    cases i with
    | inl c =>
      exact contDiffOn_fst.mul ((hC₁ c).comp contDiffOn_snd hV₁)
    | inr f' =>
      exact (contDiffOn_fst.pow _).mul ((hC₂ f').comp contDiffOn_snd hV₂)
  have hball : Metric.ball (0 : auxDef_8359 g → ℂ) ε₁ ∈ 𝓝 0 :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε₁)
  have hθ₀ : ∀ c, DifferentiableAt ℂ (fun t => matrixComplexDef_138 M (matrixComplexSumDef_16 τ t) c) 0 :=
    fun c => ((hC₁ c).differentiableOn one_ne_zero 0 (Metric.mem_ball_self hε₁)).differentiableAt
      hball
  have hΦ : DifferentiableAt ℂ (matrixComplexDef_64 M τ) (s, 0) :=
    (hsmooth.differentiableOn one_ne_zero _ hw₀).differentiableAt (hV.mem_nhds hw₀)
  have aux_sym_1515 : matrixComplexDef_64 M τ (s, 0) = Sum.elim (fun c => s * matrixComplexDef_138 M τ c)
      (fun f => s ^ auxDef_4242 g * auxDef_8630 M τ f) := by
    simp only [matrixComplexDef_64, eq_of_matrix_complex_lem_62]
  have hdim : d ≤ Module.finrank ℂ (ℂ × (auxDef_8359 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_eq_lem_98]
    omega
  obtain ⟨O, hO, h_step_51658⟩ := h_step_877 _ _ _ d 𝒢 h𝒢 (ℂ × (auxDef_8359 g → ℂ)) hdim
    (matrixComplexDef_64 M τ) V (s, 0) hV hw₀ hsmooth
    (complex_deriv_injective_of_matrix_lem_2 hs hf hθ₀ hΦ)
    (fun w hw => complex_subset_lem_3 g M (hcone w hw)) (by rwa [aux_sym_1515])
  rw [aux_sym_1515] at hO
  refine ⟨O, hO, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h_step_51658 hz
  rw [← hwz]
  exact hcone w hw

private theorem le_of_mvpoly_complex_lem_5 (h_step_32860 : mvpolyComplexAevalDef_16) {M : ℕ}
    {h : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ} {d : ℕ}
    (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_25 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hlt
  have hle : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, h_step_33053⟩ := h_step_32860 g M fun i => 𝒢.coord (Fin.castLE hle i)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) ?_
  · exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  · rw [aeval_rename]
    exact h_step_33053

private theorem complex_eval_ne_zero_of_matrix_lem {M : ℕ}
    (h_step_41361 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0)
    (h_step_32860 : mvpolyComplexAevalDef_16) (hθ : matrixComplexDistDef_4) (hW : matrixComplexDistDef_3)
    (h_step_8071 : ∀ x ∈ closure (matrixComplexDef_120 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) → x ∈ matrixComplexDef_120 g M)
    (h_step_28319 : mvpolyPolyComplexDef_28) (h_step_877 : mvpolyFinrankIdealDef_4)
    {T : Finset (aux_sym_10374 g M)} (hT : finsetDef_323 M T) {d : ℕ}
    (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ Frame g M) d)
    (h𝒢 : 𝒢.aux_decl_163 (mvpolyIdealComplexDef_25 g M) (rename Sum.inl (mvpolyComplexFinsetDef_19 T))) :
    zeroLocus ℂ (mvpolyIdealComplexDef_25 g M) ∩ {y | eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0} ⊆
      matrixComplexDef_120 g M := by
  have hd := le_of_mvpoly_complex_lem_5 h_step_32860 𝒢 h𝒢
  obtain ⟨h_step_16576, hirr, hD0, hind, -, h_step_47360, hnum, hsurj, hsep⟩ := id h𝒢
  set AuxNs2555 := {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.aux_sym_8326 ≠ 0 ∧ auxDef_8561 𝒢.eqn p.1 p.2 = 0}
  have hconn : IsConnected AuxNs2555 := h_step_28319 d 𝒢.eqn 𝒢.aux_sym_8326 h_step_16576 hirr hD0 hsep
  have : ConnectedSpace AuxNs2555 := isConnected_iff_connectedSpace.1 hconn
  let inv : (Fin d → ℂ) × ℂ → aux_sym_10374 g M ⊕ Frame g M → ℂ :=
    fun p i => auxDef_8561 (𝒢.aux_sym_1845 i) p.1 p.2 / eval p.1 𝒢.aux_sym_8326
  have hinv : ∀ y ∈ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M), eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 ≠ 0 →
      inv (𝒢.aux_sym_313 y, eval y 𝒢.sep) = y := by
    intro y hy hD
    funext i
    change auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 y) (eval y 𝒢.sep) / eval (𝒢.aux_sym_313 y) 𝒢.aux_sym_8326 = y i
    rw [← (hnum y hy hD).2 i, mul_div_cancel_left₀ _ hD]
  have hcov : ∀ p ∈ AuxNs2555, inv p ∈ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M) ∧
      𝒢.aux_sym_313 (inv p) = p.1 := by
    rintro ⟨t, u⟩ ⟨hD, hF⟩
    obtain ⟨y, hy, hc, hs⟩ := hsurj t u hD hF
    subst hc hs
    rw [hinv y hy hD]
    exact ⟨hy, rfl⟩
  have hcont : Continuous fun p : AuxNs2555 => inv p.1 :=
    continuous_pi fun i => ((continuous_of_mvpoly_lem_2 _).comp continuous_subtype_val).div
      ((MvPolynomial.continuous_eval _).comp (continuous_fst.comp continuous_subtype_val))
      fun p => p.2.1
  let S : Set AuxNs2555 := {p | inv p.1 ∈ matrixComplexDef_120 g M}
  have hclosed : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h1 : inv p.1 ∈ closure (matrixComplexDef_120 g M) := hcont.closure_preimage_subset _ hp
    obtain ⟨hz, hc⟩ := hcov p.1 p.2
    have hh := (hnum _ hz (by rw [hc]; exact p.2.1)).1
    rw [eval_rename] at hh
    exact h_step_8071 _ h1 ⟨T, hT, hh⟩
  have hopen : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨-, hc⟩ := hcov p.1 p.2
    obtain ⟨O, hO, h_step_51658⟩ := complex_nhds_mem_of_matrix_lem h_step_41361 hθ hW h_step_877 hT 𝒢 h𝒢 hd hp
      (by rw [hc]; exact p.2.1)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hO] with q hq
    exact h_step_51658 ⟨(hcov q.1 q.2).1, hq⟩
  have aux_sym_8036 : S.Nonempty := by
    have hnot := hind 𝒢.aux_sym_8326 hD0
    simp only [mvpolyIdealComplexDef_25, mem_vanishingIdeal_iff, not_forall] at hnot
    obtain ⟨z, hz, h_step_11302⟩ := hnot
    rw [aeval_eval_eq_of_mvpoly_lem_62, aeval_eval_eq_of_mvpoly_lem_29] at h_step_11302
    have h_step_18726 := complex_subset_lem_3 g M hz
    refine ⟨⟨(𝒢.aux_sym_313 z, eval z 𝒢.sep), h_step_11302, h_step_47360 z h_step_18726⟩, ?_⟩
    change inv (𝒢.aux_sym_313 z, eval z 𝒢.sep) ∈ matrixComplexDef_120 g M
    rw [hinv z h_step_18726 h_step_11302]
    exact hz
  have hS : S = Set.univ := (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left aux_sym_8036.ne_empty
  rintro y ⟨hy, h_step_27721⟩
  have hmem : (⟨(𝒢.aux_sym_313 y, eval y 𝒢.sep), h_step_27721, h_step_47360 y hy⟩ : AuxNs2555) ∈ S := hS ▸ Set.mem_univ _
  change inv (𝒢.aux_sym_313 y, eval y 𝒢.sep) ∈ matrixComplexDef_120 g M at hmem
  rwa [hinv y hy h_step_27721] at hmem

theorem aux_lem_13160 : auxDef_759 := by
  intro h_step_20964 h_step_32860 h_step_51014 hθ hW h_step_18518 h_step_7001 h_step_31251 h_step_28319 h_step_877 g
  obtain ⟨M₁, hM₁, h_step_41361⟩ := h_step_51014 g
  obtain ⟨M₂, hM₂, h_step_8071⟩ := h_step_18518 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM aux_sym_2075 x hx ⟨T, hT, hχ⟩ => ?_⟩
  have h_step_45184 := h_step_8071 M hM (dvd_trans (dvd_mul_left _ _) aux_sym_2075)
  refine h_step_45184 x ?_ ⟨T, hT, hχ⟩
  have hh : rename Sum.inl (mvpolyComplexFinsetDef_19 T) ∉ mvpolyIdealComplexDef_25 g M := by
    intro hmem
    have h0 := hx _ hmem
    rw [aeval_eval_eq_of_mvpoly_lem_62, eval_rename] at h0
    exact hχ h0
  obtain ⟨d, 𝒢, h𝒢⟩ := h_step_7001 _ _ (h_step_20964 g M) _ hh
  exact closure_mono (complex_eval_ne_zero_of_matrix_lem
    (h_step_41361 M hM (dvd_trans (dvd_mul_right _ _) aux_sym_2075)) h_step_32860 hθ hW h_step_45184 h_step_28319 h_step_877 hT 𝒢 h𝒢)
    (h_step_31251 _ _ _ d 𝒢 (h_step_20964 g M) h𝒢 hx)

end aux_sym_5167.aux_sym_6953
