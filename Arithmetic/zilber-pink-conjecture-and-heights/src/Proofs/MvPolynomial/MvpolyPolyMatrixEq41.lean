import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
import Proofs.Matrix.MatrixDetRingHom14

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem eval_eq_lem_43 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem norm_eval_le_lem {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (x : ι → ℂ) :
    ‖eval x P‖ ≤ (∑ d ∈ P.support, ‖P.coeff d‖) * ‖x‖ ^ k := by
  rw [eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  rw [← hk, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _

private theorem norm_eq_of_complex_lem_2 {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem aux_sym_10057 {κ : Type} (x : κ → ℂ) : aux_sym_5591 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem aux_lem_7253 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem aux_lem_29024 {κ : Type} {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem aux_sym_9938 (hL : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem aux_sym_10662 (hL : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, aux_sym_2869]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem aux_sym_324 (hL : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(hL g).1, show (1 : aux_sym_5458 g).1 = 1 from rfl, aux_eq_lem_9282]
  exact ((hL g).2.2.1 τ).1

private theorem aux_eq_lem_444 (hL : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 (aux_sym_47 γ⁻¹.1 τ) = τ := by
  rw [← aux_sym_10662 hL _ _ hτ, mul_inv_cancel, aux_sym_324 hL]

private theorem aux_eq_lem_11418 (hL : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ⁻¹.1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← aux_sym_10662 hL _ _ hτ, inv_mul_cancel, aux_sym_324 hL]

private theorem aux_iff_lem_995 (hL : AuxNs459) {M : ℕ} (γ : aux_sym_5458 g) :
    γ ∈ aux_sym_472 g M ↔ ∀ τ ∈ aux_sym_5808 g, aux_sym_5591 (aux_sym_9136 M τ) (aux_sym_9136 M (aux_sym_47 γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [aux_sym_324 hL]; exact aux_sym_10057 _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [aux_sym_10662 hL _ _ hτ]
    exact aux_lem_29024 (hy τ hτ) (hx _ (aux_sym_9938 hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (aux_sym_9938 hL x⁻¹ hτ)
    rw [aux_eq_lem_444 hL x hτ] at h
    exact aux_lem_7253 h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

private theorem det_complex_ne_zero_lem_5 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : AuxNs459) (γ : aux_sym_5458 g) :
    ∃ (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_6119 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, aux_sym_9136 M (aux_sym_47 γ.1 τ) (π i) = s * ζ i * aux_sym_9136 M τ i := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  refine ⟨π, ζ, hζ, fun τ hτ => ?_⟩
  obtain ⟨s, hs, hi⟩ := h τ hτ
  have hd : (den γ.1 τ).det ≠ 0 := (((hL g).2.1 γ).2 τ hτ).1
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at hs
    exact hd ((pow_eq_zero_iff hn).1 hs.symm)
  refine ⟨s, hs0, ?_, hi⟩
  have h2 := congrArg norm hs
  rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at h2
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hn).1 h2

private theorem aux_lem_21341 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : AuxNs459) (γ : aux_sym_5458 g) {τ₁ τ₂ : aux_sym_3628 g}
    (h₁ : τ₁ ∈ aux_sym_5808 g) (h₂ : τ₂ ∈ aux_sym_5808 g) (h : aux_sym_5591 (aux_sym_9136 M τ₁) (aux_sym_9136 M τ₂)) :
    aux_sym_5591 (aux_sym_9136 M (aux_sym_47 γ.1 τ₁)) (aux_sym_9136 M (aux_sym_47 γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := det_complex_ne_zero_lem_5 hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem iff_of_complex_lem_54 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : AuxNs459) (γ : aux_sym_5458 g)
    {f : aux_sym_3628 g → ℂ} (hf : f ∈ complexDef_327 (g := g) M) :
    ∃ f' ∈ complexDef_327 (g := g) M, ∀ τ ∈ aux_sym_5808 g, (f' τ = 0 ↔ f (aux_sym_47 γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := det_complex_ne_zero_lem_5 hM hB hL γ
  let q : aux_sym_6119 g M → MvPolynomial (aux_sym_6119 g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (aux_sym_9136 M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : aux_sym_9136 M (aux_sym_47 γ.1 τ) = s • fun j => ζ (π.symm j) * aux_sym_9136 M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have aux_sym_398 : eval (aux_sym_9136 M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * aux_sym_9136 M τ (π.symm j)) P := by
    change aeval (aux_sym_9136 M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * aux_sym_9136 M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (aux_sym_9136 M τ) (bind₁ q P) = 0 ↔ eval (aux_sym_9136 M (aux_sym_47 γ.1 τ)) P = 0
  rw [hact, eval_eq_lem_43 hP, aux_sym_398, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem eval_of_mvpoly_complex_lem_11 (hB : Base g M c 𝒯) (P : MvPolynomial (aux_sym_6119 g M) ℂ) :
    matrixComplexDerivDef_4 fun τ => eval (aux_sym_9136 M τ) P := by
  unfold matrixComplexDerivDef_4
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.aux_sym_5811 i)

end Base

theorem aux_lem_5356 : aux_sym_10 := by
  intro g M 𝒯 h_step_4813
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := h_step_4813
  have hL := aux_lem_15994
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (aux_sym_472 g M).Normal := ⟨fun n hn γ => by
    rw [aux_iff_lem_995 hL] at hn ⊢
    intro τ hτ
    have h₁ := aux_sym_9938 hL γ⁻¹ hτ
    have h := aux_lem_21341 hM hB hL γ h₁ (aux_sym_9938 hL n h₁) (hn _ h₁)
    rwa [aux_eq_lem_444 hL γ hτ, ← aux_sym_10662 hL _ _ h₁, ← aux_sym_10662 hL _ _ hτ] at h⟩
  refine ⟨aux_iff_lem_995 hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : aux_sym_5458 g, ∃ p : (aux_sym_6119 g M ≃ aux_sym_6119 g M) × (aux_sym_6119 g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ aux_sym_5808 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, aux_sym_9136 M (aux_sym_47 γ.1 τ) (p.1 i) = s * p.2 i * aux_sym_9136 M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := det_complex_ne_zero_lem_5 hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := aux_sym_6119 g M ≃ aux_sym_6119 g M)).prod
        (Set.Finite.pi (t := fun _ : aux_sym_6119 g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have h_step_44515 : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ aux_sym_472 g M := by
      intro γ δ e
      rw [aux_iff_lem_995 hL]
      intro τ hτ
      have h₁ := aux_sym_9938 hL γ⁻¹ hτ
      obtain ⟨s, hs, aux_sym_4847⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, aux_sym_4369⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, aux_sym_9136 M τ ((Φ δ).1 i) = s * (Φ δ).2 i * aux_sym_9136 M (aux_sym_47 γ⁻¹.1 τ) i := by
        intro i
        have h := aux_sym_4847 i
        rwa [e, aux_eq_lem_444 hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, aux_sym_4786⟩ := hB.aux_sym_4076 _ (aux_sym_9938 hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact aux_sym_4786 (Finset.prod_eq_zero hi (by rw [aux_sym_4369, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [aux_sym_10662 hL _ _ hτ, aux_sym_4369, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (aux_sym_5458 g ⧸ aux_sym_472 g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : aux_sym_5458 g ⧸ aux_sym_472 g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : aux_sym_5458 g ⧸ aux_sym_472 g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (h_step_44515 _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, aux_sym_4786⟩ := hB.aux_sym_4076 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact aux_sym_4786 (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ complexDef_327 M ∧ ∃ f ∈ T, ∀ τ ∈ aux_sym_5808 g, (f' τ = 0 ↔ f (aux_sym_47 γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨aux_sym_9938 hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (aux_sym_9938 hL γ hσ)).2 ?_⟩
      rw [aux_eq_lem_11418 hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨aux_sym_47 γ⁻¹.1 τ, ⟨aux_sym_9938 hL _ hτ, fun f hf => ?_⟩, aux_eq_lem_444 hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := iff_of_complex_lem_54 hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨aux_sym_9938 hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (aux_iff_lem_995 hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (aux_sym_9136 M (aux_sym_47 γ.1 τ')) P = 0
      have h_step_51736 : eval (aux_sym_9136 M τ') P = 0 := h0
      rw [e, eval_eq_lem_43 hP, h_step_51736, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (aux_sym_324 hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := det_complex_ne_zero_lem_5 hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ = ‖s‖ * ‖aux_sym_9136 M τ‖ := by
      rw [← norm_smul]
      refine norm_eq_of_complex_lem_2 π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨eval_of_mvpoly_complex_lem_11 hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (aux_sym_9136 M τ') P = s ^ k * eval (aux_sym_9136 M τ) P
      rw [e, eval_eq_lem_43 hP]
    · exact norm_eval_le_lem hP _

end aux_sym_9078
