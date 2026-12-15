import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section

namespace MatrixLinearNs2372.PolynomialRingsNs642

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def IsCardLtPred2 (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g M)).factorial

private theorem polynomial_rings_lt_lem_52 {M : ℕ} (hM : 0 < M) : 0 < IsCardLtPred2 g M := by
  unfold IsCardLtPred2; have := Nat.factorial_pos (Fintype.card (MatrixLinearNs1568 g M)); positivity

private theorem card_mem_lem_26 (g M : ℕ) : Even (IsCardLtPred2 g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g M)).factorial, by unfold IsCardLtPred2; ring⟩

private theorem core_arithmetic_eq_lem_24950 (hL2 : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hQ⟩ := hL2 g
  have hmul : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := by
    ext i j; simp [combinatoricsGraphDef_32, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (mvpoly_poly_submodule_exists_lem_6 δ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 γ).1]

private theorem polynomial_rings_mem_lem_578 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1

private theorem polynomial_rings_eq_lem_5172 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : arithmeticAction (-γ.1) τ = arithmeticAction γ.1 τ := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, h1, hQ⟩ := hL2 g
  have hneg : combinatoricsGraphDef_32 (-γ.1) = -1 * combinatoricsGraphDef_32 γ.1 := by ext i j; simp [combinatoricsGraphDef_32]
  have hm1 : (-1 : AbelianHeightsNs14 g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem matrix_det_ne_zero_lem (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem det_eq_lem_348 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hB : Base g M c 𝒯) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (coeff_ne_zero_of_val_lem : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ≠ 0) {s : ℂ}
    (hs : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ) = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) :
    s ^ (2 * IsCardLtPred2 g M) = (den γ.1 τ).det ^ IsCardLtPred2 g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ (π i) = t * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ≠ 0 := by
    by_contra! h0; exact coeff_ne_zero_of_val_lem (funext h0)
  have h_step_hyp_28920 : ∀ m : ℕ, s ^ m * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (MatrixLinearNs1568 g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have IsConvexMeasureExistsPred82 : (∏ j ∈ Finset.range (Fintype.card (MatrixLinearNs1568 g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := h_step_hyp_28920 (Fintype.card (MatrixLinearNs1568 g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show IsCardLtPred2 g M = 8 * M ^ 2 * (Fintype.card (MatrixLinearNs1568 g M)).factorial from rfl]
  generalize (Fintype.card (MatrixLinearNs1568 g M)).factorial = n at hsn' IsConvexMeasureExistsPred82 ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' IsConvexMeasureExistsPred82
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, IsConvexMeasureExistsPred82]; ring

private theorem det_eq_lem_270 (hL2 : ArtinGaloisNs94) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {k : ℕ} {f : ArtinGaloisNs1088 g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f)
    {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ artin_galois_exists_of_submodule_lem g M) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    f (arithmeticAction γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (arithmeticAction γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : IsMultiplicativeSpectrumPoint g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', polynomial_rings_eq_lem_5172 hL2 γ hτ, matrix_det_ne_zero_lem, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem matrix_prop_lem_16 {c : ℝ} (hc : 0 < c) {τ : ArtinGaloisNs1088 g} (hτ : CombinatoricsGraphNs10 c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem norm_le_lem_1054 (hL2 : ArtinGaloisNs94) (h_step_hyp_7288 : PolynomialRingsNs1328) (hA2 : MatrixLinearNs2) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {k : ℕ} {f : ArtinGaloisNs1088 g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ absDef_314 g, ‖f τ‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, h_step_hyp_26672, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, h_exists_hyp_268⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) := Fintype.ofFinite _
  choose C hC using fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hτ
  have hh : ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ ∈ artin_galois_exists_of_submodule_lem g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : arithmeticAction γ.1 τ ∈ absDef_314 g := hγ.1
  have hX := core_arithmetic_eq_lem_24950 hL2 ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ γ hτ
  have h1 : ‖f (arithmeticAction (((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases det_eq_lem_270 hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (matrix_prop_lem_16 hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (h_exists_hyp_268 _ ((h_step_hyp_7288 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have h_step_hyp_5396 : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have h_step_hyp_4904 := norm_nonneg (den ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹.1 (arithmeticAction γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹.1 (arithmeticAction γ.1 τ)).det‖ = E at h2 h4 h_step_hyp_4904
  have hE : E * δ ^ 2 ≤ D * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (arithmeticAction ((QuotientGroup.mk γ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M).out)⁻¹.1
          (arithmeticAction γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (2 * k)) := by ring
  have artin_galois_eq_lem_4406 := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact artin_galois_eq_lem_4406

private theorem matrix_norm_le_lem_10 (h_step_hyp_21602 : IsMatrixNormExistsPred10) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ absDef_314 g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ≤ B := by
  choose C hC using fun i : MatrixLinearNs1568 g M => h_step_hyp_21602 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem polynomial_rings_eq_lem_694 (hL2 : ArtinGaloisNs94) (h_step_hyp_7288 : PolynomialRingsNs1328) (hA2 : MatrixLinearNs2) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {k : ℕ} {f : ArtinGaloisNs1088 g → ℂ} (hΓ : Over Γ M) (hf : IsForm Γ k f) :
    NormStruct20 M (2 * IsCardLtPred2 g M * k) fun τ => f τ ^ IsCardLtPred2 g M := by
  obtain ⟨C, hC⟩ := norm_le_lem_1054 hL2 h_step_hyp_7288 hA2 hl hΓ hf
  obtain ⟨-, -, -, h_step_hyp_55310, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ IsCardLtPred2 g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact h_step_hyp_55310 τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have h_eq_hyp_322 := det_eq_lem_348 hB γ hτ (h_step_hyp_55310 τ hτ) hs
    show f (arithmeticAction γ.1 τ) ^ IsCardLtPred2 g M = s ^ (2 * IsCardLtPred2 g M * k) * f τ ^ IsCardLtPred2 g M
    rw [pow_mul s (2 * _) k, h_eq_hyp_322]
    rcases det_eq_lem_270 hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(card_mem_lem_26 g M).neg_pow]; ring
  · calc ‖f τ ^ IsCardLtPred2 g M‖ = ‖f τ‖ ^ IsCardLtPred2 g M := norm_pow _ _
      _ ≤ (|C| * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (2 * k)) ^ IsCardLtPred2 g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ IsCardLtPred2 g M * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (2 * IsCardLtPred2 g M * k) := by ring

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_482 (hL2 : ArtinGaloisNs94) (hA2 : MatrixLinearNs2) (h_step_hyp_21602 : IsMatrixNormExistsPred10) {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hl : ConvexMeasureCellNs8 g M 𝒯) (k : ℕ) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ) (hP : P.IsHomogeneous k) :
    IsForm (artin_galois_exists_of_submodule_lem g M) (IsCardLtPred2 g M * k) fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P ^ (2 * IsCardLtPred2 g M) := by
  obtain ⟨hstab, -, -, h_step_hyp_55310, -, -, hnorm, sumDef_264⟩ := hA2 g M 𝒯 hl
  have hu := sumDef_264 k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.artin_galois_prop_lem_1672.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have h_eq_hyp_322 := det_eq_lem_348 hB γ hτ (h_step_hyp_55310 τ hτ) hs
    have hinv := hu.inv τ hτ (arithmeticAction γ.1 τ) (polynomial_rings_mem_lem_578 hL2 γ hτ) s hs
    show eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) P ^ (2 * IsCardLtPred2 g M) =
      (den γ.1 τ).det ^ (IsCardLtPred2 g M * k) * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P ^ (2 * IsCardLtPred2 g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, h_eq_hyp_322]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, h_step_hyp_16512⟩ := matrix_norm_le_lem_10 h_step_hyp_21602 M hc
    refine ⟨|C₀| ^ (2 * IsCardLtPred2 g M) * B ^ (2 * IsCardLtPred2 g M * k), fun τ hτ hpos => ?_⟩
    have hX := polynomial_rings_mem_lem_578 hL2 γ hτ
    calc ‖eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) P ^ (2 * IsCardLtPred2 g M)‖
        = ‖eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)) P‖ ^ (2 * IsCardLtPred2 g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ k) ^ (2 * IsCardLtPred2 g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * IsCardLtPred2 g M) * (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 τ)‖ ^ 2) ^ (IsCardLtPred2 g M * k) := by ring
      _ = |C₀| ^ (2 * IsCardLtPred2 g M) * (‖(den γ.1 τ).det‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2) ^ (IsCardLtPred2 g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * IsCardLtPred2 g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (IsCardLtPred2 g M * k) := by
          gcongr; exact h_step_hyp_16512 τ hτ hpos
      _ = |C₀| ^ (2 * IsCardLtPred2 g M) * B ^ (2 * IsCardLtPred2 g M * k) * ‖(den γ.1 τ).det‖ ^ (IsCardLtPred2 g M * k) := by
          ring

end MatrixLinearNs2372.PolynomialRingsNs642

open MatrixLinearNs2372.PolynomialRingsNs642 in
theorem MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_3650 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixNormExistsPred10 → MatrixLinearNs2372.IsMvpolyPolyExistsPred148 := by
  intro hL2 h_step_hyp_7288 hA2 h_step_hyp_21602 g M 𝒯 hl
  exact ⟨IsCardLtPred2 g M, polynomial_rings_lt_lem_52 hl.1, fun Γ k f hΓ hf => polynomial_rings_eq_lem_694 hL2 h_step_hyp_7288 hA2 hl hΓ hf,
    fun k P hP => polynomial_rings_eq_of_mvpoly_poly_lem_482 hL2 hA2 h_step_hyp_21602 hl k P hP⟩
