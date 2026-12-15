import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem mvpoly_poly_eq_lem_864 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : ι → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hk : ∑ i, d i = k := by
    rw [← Finsupp.degree_eq_sum]; exact (hP.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hk]
  ring

private theorem mvpoly_poly_tot_deg_le_lem_186 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ}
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

private theorem norm_eq_lem_20 {ι : Type} [Fintype ι] (π : ι ≃ ι) (a b : ι → ℂ)
    (h : ∀ i, ‖a (π i)‖ = ‖b i‖) : ‖a‖ = ‖b‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [← π.apply_symm_apply j, h]; exact norm_le_pi_norm b _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← h]; exact norm_le_pi_norm a _)

private theorem combinatorics_graph_eq_lem_5790 {κ : Type} (x : κ → ℂ) : ConvexMeasureNs1122 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

private theorem matrix_linear_eq_lem_3008 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) : ConvexMeasureNs1122 y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem matrix_linear_eq_lem_12252 {κ : Type} {x y z : κ → ℂ} (h : ConvexMeasureNs1122 x y) (h' : ConvexMeasureNs1122 y z) : ConvexMeasureNs1122 x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := by
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ)
  exact Matrix.map_mul

private theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem polynomial_rings_mem_lem_578 (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem core_arithmetic_eq_lem_24950 (hL : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  simp only [(hL g).1]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, matrix_eq_lem_772]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 γ).1

private theorem core_arithmetic_eq_lem_248 (hL : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [(hL g).1, show (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from rfl, matrix_eq_lem_1702]
  exact ((hL g).2.2.1 τ).1

private theorem core_arithmetic_eq_lem_540 (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 (arithmeticAction γ⁻¹.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 hL _ _ hτ, mul_inv_cancel, core_arithmetic_eq_lem_248 hL]

private theorem core_arithmetic_eq_lem_17706 (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ⁻¹.1 (arithmeticAction γ.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 hL _ _ hτ, inv_mul_cancel, core_arithmetic_eq_lem_248 hL]

private theorem combinatorics_graph_iff_lem_204 (hL : ArtinGaloisNs94) {M : ℕ} (γ : IsMultiplicativeSpectrumPoint g) :
    γ ∈ artin_galois_exists_of_submodule_lem g M ↔ ∀ τ ∈ absDef_314 g, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro τ _; rw [core_arithmetic_eq_lem_248 hL]; exact combinatorics_graph_eq_lem_5790 _
  | mul x y _ _ hx hy =>
    intro τ hτ
    rw [core_arithmetic_eq_lem_24950 hL _ _ hτ]
    exact matrix_linear_eq_lem_12252 (hy τ hτ) (hx _ (polynomial_rings_mem_lem_578 hL y hτ))
  | inv x _ hx =>
    intro τ hτ
    have h := hx _ (polynomial_rings_mem_lem_578 hL x⁻¹ hτ)
    rw [core_arithmetic_eq_lem_540 hL x hτ] at h
    exact matrix_linear_eq_lem_3008 h

section Base
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

private theorem det_norm_ne_zero_lem_4 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) :
    ∃ (π : MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
      ∀ τ ∈ absDef_314 g, ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ^ 2 = ‖(den γ.1 τ).det‖ ∧
        ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) (π i) = s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := by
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

private theorem combinatorics_graph_prop_lem_1018 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ₁ τ₂ : ArtinGaloisNs1088 g}
    (h₁ : τ₁ ∈ absDef_314 g) (h₂ : τ₂ ∈ absDef_314 g) (h : ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ₁) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ₂)) :
    ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ₁)) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ₂)) := by
  obtain ⟨π, ζ, -, hm⟩ := det_norm_ne_zero_lem_4 hM hB hL γ
  obtain ⟨s₁, hs₁, -, e₁⟩ := hm τ₁ h₁
  obtain ⟨s₂, hs₂, -, e₂⟩ := hm τ₂ h₂
  obtain ⟨t, ht, e⟩ := h
  refine ⟨s₂ * t / s₁, div_ne_zero (mul_ne_zero hs₂ ht) hs₁, funext fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  rw [Pi.smul_apply, smul_eq_mul, e₁, e₂, e, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hs₁]
  ring

private theorem combinatorics_graph_prop_lem_714 (hM : 0 < M) (hB : Base g M c 𝒯) (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g)
    {f : ArtinGaloisNs1088 g → ℂ} (hf : f ∈ artinGaloisDef_872 (g := g) M) :
    ∃ f' ∈ artinGaloisDef_872 (g := g) M, ∀ τ ∈ absDef_314 g, (f' τ = 0 ↔ f (arithmeticAction γ.1 τ) = 0) := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨π, ζ, -, hm⟩ := det_norm_ne_zero_lem_4 hM hB hL γ
  let q : MatrixLinearNs1568 g M → MvPolynomial (MatrixLinearNs1568 g M) ℂ := fun j => C (ζ (π.symm j)) * X (π.symm j)
  have hQ : (bind₁ q P).IsHomogeneous k := by
    have h := hP.aeval q (n := 1) fun j => isHomogeneous_C_mul_X _ _
    rwa [one_mul, aeval_eq_bind₁] at h
  refine ⟨fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (bind₁ q P), ⟨k, _, hQ, fun _ => trivial, rfl⟩, fun τ hτ => ?_⟩
  obtain ⟨s, hs, -, e⟩ := hm τ hτ
  have hact : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) = s • fun j => ζ (π.symm j) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [e, Pi.smul_apply, smul_eq_mul, π.symm_apply_apply]
    ring
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (bind₁ q P) = eval (fun j => ζ (π.symm j) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π.symm j)) P := by
    change aeval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (bind₁ q P) = aeval (fun j => ζ (π.symm j) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π.symm j)) P
    rw [aeval_bind₁]
    refine congrArg (fun F => aeval F P) (funext fun j => ?_)
    simp [q]
  show eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (bind₁ q P) = 0 ↔ eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) P = 0
  rw [hact, mvpoly_poly_eq_lem_864 hP, matrix_linear_eq_of_mvpoly_poly_lem_12, mul_eq_zero_iff_left (pow_ne_zero k hs)]

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_22 (hB : Base g M c 𝒯) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ) :
    IsDiffOnDiffMatrixMemPred fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P := by
  unfold IsDiffOnDiffMatrixMemPred
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hB.artin_galois_prop_lem_1672 i)

end Base

theorem core_arithmetic_le_lem_1154 : MatrixLinearNs2 := by
  intro g M 𝒯 h_step_hyp_5480
  obtain ⟨hM, -, c, c', η, -, -, -, -, -, hB⟩ := h_step_hyp_5480
  have hL := abelian_heights_eq_lem_1568
  have hn : 8 * M ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have hN : (artin_galois_exists_of_submodule_lem g M).Normal := ⟨fun n hn γ => by
    rw [combinatorics_graph_iff_lem_204 hL] at hn ⊢
    intro τ hτ
    have h₁ := polynomial_rings_mem_lem_578 hL γ⁻¹ hτ
    have h := combinatorics_graph_prop_lem_1018 hM hB hL γ h₁ (polynomial_rings_mem_lem_578 hL n h₁) (hn _ h₁)
    rwa [core_arithmetic_eq_lem_540 hL γ hτ, ← core_arithmetic_eq_lem_24950 hL _ _ h₁, ← core_arithmetic_eq_lem_24950 hL _ _ hτ] at h⟩
  refine ⟨combinatorics_graph_iff_lem_204 hL, hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have key : ∀ γ : IsMultiplicativeSpectrumPoint g, ∃ p : (MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M) × (MatrixLinearNs1568 g M → ℂ), (∀ i, p.2 i ^ (8 * M ^ 2) = 1) ∧
        ∀ τ ∈ absDef_314 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) (p.1 i) = s * p.2 i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i :=
      fun γ => by
        obtain ⟨π, ζ, hζ, h⟩ := det_norm_ne_zero_lem_4 hM hB hL γ
        exact ⟨(π, ζ), hζ, fun τ hτ => by
          obtain ⟨s, hs, -, e⟩ := h τ hτ
          exact ⟨s, hs, e⟩⟩
    choose Φ hΦ using key
    have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite :=
      (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
        exact hz
    have hfin : (Set.range Φ).Finite :=
      ((Set.finite_univ (α := MatrixLinearNs1568 g M ≃ MatrixLinearNs1568 g M)).prod
        (Set.Finite.pi (t := fun _ : MatrixLinearNs1568 g M => {z : ℂ | z ^ (8 * M ^ 2) = 1}) fun _ => hroots)).subset
        (by rintro _ ⟨γ, rfl⟩; exact ⟨trivial, fun i _ => (hΦ γ).1 i⟩)
    have h_step_hyp_50286 : ∀ γ δ, Φ γ = Φ δ → δ * γ⁻¹ ∈ artin_galois_exists_of_submodule_lem g M := by
      intro γ δ e
      rw [combinatorics_graph_iff_lem_204 hL]
      intro τ hτ
      have h₁ := polynomial_rings_mem_lem_578 hL γ⁻¹ hτ
      obtain ⟨s, hs, sum_eq_lem_1098⟩ := (hΦ γ).2 _ h₁
      obtain ⟨t, -, measurableDef_2⟩ := (hΦ δ).2 _ h₁
      have es' : ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ((Φ δ).1 i) = s * (Φ δ).2 i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ⁻¹.1 τ) i := by
        intro i
        have h := sum_eq_lem_1098 i
        rwa [e, core_arithmetic_eq_lem_540 hL γ hτ] at h
      refine ⟨t / s, div_ne_zero ?_ hs, funext fun j => ?_⟩
      · rintro rfl
        obtain ⟨T, hT, val_fld_2864⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (polynomial_rings_mem_lem_578 hL δ h₁)
        obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
        obtain ⟨i', rfl⟩ := (Φ δ).1.surjective i
        exact val_fld_2864 (Finset.prod_eq_zero hi (by rw [measurableDef_2, zero_mul, zero_mul]))
      · obtain ⟨i, rfl⟩ := (Φ δ).1.surjective j
        rw [core_arithmetic_eq_lem_24950 hL _ _ hτ, measurableDef_2, Pi.smul_apply, smul_eq_mul, es', div_mul_eq_mul_div, eq_div_iff hs]
        ring
    have : Finite (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) := by
      have : Finite (Set.range Φ) := hfin.to_subtype
      refine Finite.of_surjective
        (fun p : Set.range Φ => (QuotientGroup.mk p.2.choose : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M)) fun q => ?_
      induction q using QuotientGroup.induction_on with
      | H γ =>
        refine ⟨⟨Φ γ, γ, rfl⟩, ?_⟩
        have hc := (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose_spec
        show (QuotientGroup.mk _ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = QuotientGroup.mk γ
        rw [QuotientGroup.eq]
        simpa [mul_assoc] using hN.conj_mem _ (h_step_hyp_50286 _ _ hc) (⟨γ, rfl⟩ : Φ γ ∈ Set.range Φ).choose⁻¹
    exact Subgroup.finiteIndex_of_finite_quotient
  ·
    intro τ hτ h0
    obtain ⟨T, hT, val_fld_2864⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
    exact val_fld_2864 (Finset.prod_eq_zero hi (congrFun h0 i))
  ·
    rintro γ W ⟨T, hT, rfl⟩
    refine ⟨{f' | f' ∈ artinGaloisDef_872 M ∧ ∃ f ∈ T, ∀ τ ∈ absDef_314 g, (f' τ = 0 ↔ f (arithmeticAction γ⁻¹.1 τ) = 0)},
      fun f' hf' => hf'.1, ?_⟩
    ext τ
    constructor
    · rintro ⟨σ, ⟨hσ, hz⟩, rfl⟩
      refine ⟨polynomial_rings_mem_lem_578 hL γ hσ, fun f' ⟨_, f, hf, hiff⟩ => (hiff _ (polynomial_rings_mem_lem_578 hL γ hσ)).2 ?_⟩
      rw [core_arithmetic_eq_lem_17706 hL γ hσ]
      exact hz f hf
    · rintro ⟨hτ, hz⟩
      refine ⟨arithmeticAction γ⁻¹.1 τ, ⟨polynomial_rings_mem_lem_578 hL _ hτ, fun f hf => ?_⟩, core_arithmetic_eq_lem_540 hL γ hτ⟩
      obtain ⟨f', hf', hiff⟩ := combinatorics_graph_prop_lem_714 hM hB hL γ⁻¹ (hT hf)
      exact (hiff τ hτ).1 (hz f' ⟨hf', f, hf, hiff⟩)
  ·
    rintro W ⟨T, hT, rfl⟩
    ext τ
    constructor
    · rintro ⟨γ, hγ, τ', ⟨hτ', hz⟩, rfl⟩
      refine ⟨polynomial_rings_mem_lem_578 hL γ hτ', fun f hf => ?_⟩
      obtain ⟨t, -, e⟩ := (combinatorics_graph_iff_lem_204 hL γ).1 hγ τ' hτ'
      have h0 := hz f hf
      obtain ⟨k, P, hP, -, rfl⟩ := hT hf
      show eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ')) P = 0
      have h_deriv_hyp_28 : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') P = 0 := h0
      rw [e, mvpoly_poly_eq_lem_864 hP, h_deriv_hyp_28, mul_zero]
    · intro hτ
      exact ⟨1, one_mem _, τ, hτ, (core_arithmetic_eq_lem_248 hL τ).symm⟩
  ·
    intro γ τ hτ
    obtain ⟨π, ζ, hζ, hm⟩ := det_norm_ne_zero_lem_4 hM hB hL γ
    obtain ⟨s, -, hs, e⟩ := hm τ hτ
    have h : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ = ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ := by
      rw [← norm_smul]
      refine norm_eq_lem_20 π _ _ fun i => ?_
      rw [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_eq_one_of_pow_eq_one (hζ i) hn, mul_one]
    rw [h, mul_pow, hs]
  ·
    intro k P hP
    refine ⟨combinatorics_graph_eq_of_mvpoly_poly_lem_22 hB P, fun τ _ τ' _ s e => ?_, ⟨∑ d ∈ P.support, ‖P.coeff d‖, fun τ _ => ?_⟩⟩
    · show eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') P = s ^ k * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P
      rw [e, mvpoly_poly_eq_lem_864 hP]
    · exact mvpoly_poly_tot_deg_le_lem_186 hP _

end MatrixLinearNs2372
