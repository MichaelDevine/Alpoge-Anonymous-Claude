import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixSubmodule31
set_option autoImplicit false

noncomputable section

namespace aux_sym_9078.AuxNs2023

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def cardDef_45 (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (aux_sym_6119 g M)).factorial

private theorem aux_lt_lem_262 {M : ℕ} (hM : 0 < M) : 0 < cardDef_45 g M := by
  unfold cardDef_45; have := Nat.factorial_pos (Fintype.card (aux_sym_6119 g M)); positivity

private theorem aux_lem_10719 (g M : ℕ) : Even (cardDef_45 g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (aux_sym_6119 g M)).factorial, by unfold cardDef_45; ring⟩

private theorem aux_sym_10662 (hL2 : AuxNs459) (γ δ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (γ * δ).1 τ = aux_sym_47 γ.1 (aux_sym_47 δ.1 τ) := by
  obtain ⟨hact, aux_sym_2720, -, hQ⟩ := hL2 g
  have hmul : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := by
    ext i j; simp [aux_sym_345, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (aux_sym_2720 δ).1).2 τ hτ).2.2 _ (aux_sym_2720 γ).1]

private theorem aux_sym_9938 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨hact, aux_sym_2720, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (aux_sym_2720 γ).1).2 τ hτ).1

private theorem aux_sym_7709 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := by
  obtain ⟨hact, aux_sym_2720, h1, hQ⟩ := hL2 g
  have hneg : aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 := by ext i j; simp [aux_sym_345]
  have hm1 : (-1 : AuxNs196 g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem aux_eq_lem_227 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem det_eq_of_complex_finset_lem {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hB : Base g M c 𝒯) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (aux_sym_8036 : aux_sym_9136 M τ ≠ 0) {s : ℂ}
    (hs : aux_sym_9136 M (aux_sym_47 γ.1 τ) = s • aux_sym_9136 M τ) :
    s ^ (2 * cardDef_45 g M) = (den γ.1 τ).det ^ cardDef_45 g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * aux_sym_9136 M τ (π i) = t * ζ i * aux_sym_9136 M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, aux_sym_9136 M τ i ≠ 0 := by
    by_contra! h0; exact aux_sym_8036 (funext h0)
  have h_step_25556 : ∀ m : ℕ, s ^ m * aux_sym_9136 M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * aux_sym_9136 M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (aux_sym_6119 g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have aux_sym_5944 : (∏ j ∈ Finset.range (Fintype.card (aux_sym_6119 g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := h_step_25556 (Fintype.card (aux_sym_6119 g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show cardDef_45 g M = 8 * M ^ 2 * (Fintype.card (aux_sym_6119 g M)).factorial from rfl]
  generalize (Fintype.card (aux_sym_6119 g M)).factorial = n at hsn' aux_sym_5944 ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' aux_sym_5944
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, aux_sym_5944]; ring

private theorem aux_sym_8251 (hL2 : AuxNs459) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (aux_sym_5458 g)} {k : ℕ} {f : aux_sym_3628 g → ℂ} (hΓ : Over Γ M) (hf : AuxNs2025 Γ k f)
    {γ : aux_sym_5458 g} (hγ : γ ∈ aux_sym_472 g M) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    f (aux_sym_47 γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (aux_sym_47 γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.aux_sym_6874 γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : aux_sym_5458 g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', aux_sym_7709 hL2 γ hτ, aux_eq_lem_227, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem matrix_lem_34 {c : ℝ} (hc : 0 < c) {τ : aux_sym_3628 g} (hτ : AuxNs143 c τ) :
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

private theorem norm_le_of_complex_lem_162 (hL2 : AuxNs459) (h_step_6398 : aux_sym_6087) (hA2 : aux_sym_10) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} {k : ℕ} {f : aux_sym_3628 g → ℂ} (hΓ : Over Γ M) (hf : AuxNs2025 Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g, ‖f τ‖ ≤ C * ‖aux_sym_9136 M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, h_step_23599, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, h_step_31253⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (aux_sym_5458 g ⧸ aux_sym_472 g M) := Fintype.ofFinite _
  choose C hC using fun q : aux_sym_5458 g ⧸ aux_sym_472 g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hτ
  have hh : ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ ∈ aux_sym_472 g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := hγ.1
  have hX := aux_sym_10662 hL2 ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ γ hτ
  have h1 : ‖f (aux_sym_47 (((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases aux_sym_8251 hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (matrix_lem_34 hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (h_step_31253 _ ((h_step_6398 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have h_step_4739 : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have h_step_4308 := norm_nonneg (den ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹.1 (aux_sym_47 γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹.1 (aux_sym_47 γ.1 τ)).det‖ = E at h2 h4 h_step_4308
  have hE : E * δ ^ 2 ≤ D * ‖aux_sym_9136 M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖aux_sym_9136 M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (aux_sym_47 ((QuotientGroup.mk γ : aux_sym_5458 g ⧸ aux_sym_472 g M).out)⁻¹.1
          (aux_sym_47 γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖aux_sym_9136 M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖aux_sym_9136 M τ‖ ^ (2 * k)) := by ring
  have aux_sym_4918 := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact aux_sym_4918

private theorem matrix_norm_le_lem_3 (h_step_19113 : matrixNormDef) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ aux_sym_5808 g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖aux_sym_9136 M τ‖ ≤ B := by
  choose C hC using fun i : aux_sym_6119 g M => h_step_19113 g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem of_subgroup_complex_lem_3 (hL2 : AuxNs459) (h_step_6398 : aux_sym_6087) (hA2 : aux_sym_10) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) {Γ : Subgroup (aux_sym_5458 g)} {k : ℕ} {f : aux_sym_3628 g → ℂ} (hΓ : Over Γ M) (hf : AuxNs2025 Γ k f) :
    ComplexNormStruct2 M (2 * cardDef_45 g M * k) fun τ => f τ ^ cardDef_45 g M := by
  obtain ⟨C, hC⟩ := norm_le_of_complex_lem_162 hL2 h_step_6398 hA2 hl hΓ hf
  obtain ⟨-, -, -, h_step_48973, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ cardDef_45 g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact h_step_48973 τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have h_step_2030 := det_eq_of_complex_finset_lem hB γ hτ (h_step_48973 τ hτ) hs
    show f (aux_sym_47 γ.1 τ) ^ cardDef_45 g M = s ^ (2 * cardDef_45 g M * k) * f τ ^ cardDef_45 g M
    rw [pow_mul s (2 * _) k, h_step_2030]
    rcases aux_sym_8251 hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(aux_lem_10719 g M).neg_pow]; ring
  · calc ‖f τ ^ cardDef_45 g M‖ = ‖f τ‖ ^ cardDef_45 g M := norm_pow _ _
      _ ≤ (|C| * ‖aux_sym_9136 M τ‖ ^ (2 * k)) ^ cardDef_45 g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ cardDef_45 g M * ‖aux_sym_9136 M τ‖ ^ (2 * cardDef_45 g M * k) := by ring

private theorem aux_lem_11544 (hL2 : AuxNs459) (hA2 : aux_sym_10) (h_step_19113 : matrixNormDef) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (hl : AuxNs5727 g M 𝒯) (k : ℕ) (P : MvPolynomial (aux_sym_6119 g M) ℂ) (hP : P.IsHomogeneous k) :
    AuxNs2025 (aux_sym_472 g M) (cardDef_45 g M * k) fun τ => eval (aux_sym_9136 M τ) P ^ (2 * cardDef_45 g M) := by
  obtain ⟨hstab, -, -, h_step_48973, -, -, hnorm, aux_sym_4336⟩ := hA2 g M 𝒯 hl
  have hu := aux_sym_4336 k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.aux_sym_5811.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have h_step_2030 := det_eq_of_complex_finset_lem hB γ hτ (h_step_48973 τ hτ) hs
    have hinv := hu.inv τ hτ (aux_sym_47 γ.1 τ) (aux_sym_9938 hL2 γ hτ) s hs
    show eval (aux_sym_9136 M (aux_sym_47 γ.1 τ)) P ^ (2 * cardDef_45 g M) =
      (den γ.1 τ).det ^ (cardDef_45 g M * k) * eval (aux_sym_9136 M τ) P ^ (2 * cardDef_45 g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, h_step_2030]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, h_step_14542⟩ := matrix_norm_le_lem_3 h_step_19113 M hc
    refine ⟨|C₀| ^ (2 * cardDef_45 g M) * B ^ (2 * cardDef_45 g M * k), fun τ hτ hpos => ?_⟩
    have hX := aux_sym_9938 hL2 γ hτ
    calc ‖eval (aux_sym_9136 M (aux_sym_47 γ.1 τ)) P ^ (2 * cardDef_45 g M)‖
        = ‖eval (aux_sym_9136 M (aux_sym_47 γ.1 τ)) P‖ ^ (2 * cardDef_45 g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ k) ^ (2 * cardDef_45 g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * cardDef_45 g M) * (‖aux_sym_9136 M (aux_sym_47 γ.1 τ)‖ ^ 2) ^ (cardDef_45 g M * k) := by ring
      _ = |C₀| ^ (2 * cardDef_45 g M) * (‖(den γ.1 τ).det‖ * ‖aux_sym_9136 M τ‖ ^ 2) ^ (cardDef_45 g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * cardDef_45 g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (cardDef_45 g M * k) := by
          gcongr; exact h_step_14542 τ hτ hpos
      _ = |C₀| ^ (2 * cardDef_45 g M) * B ^ (2 * cardDef_45 g M * k) * ‖(den γ.1 τ).det‖ ^ (cardDef_45 g M * k) := by
          ring

end aux_sym_9078.AuxNs2023

open aux_sym_9078.AuxNs2023 in
theorem aux_sym_9078.AuxNs2023.aux_lem_16316 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.aux_sym_10 → aux_sym_9078.matrixNormDef → aux_sym_9078.mvpolySubgroupComplexDef_13 := by
  intro hL2 h_step_6398 hA2 h_step_19113 g M 𝒯 hl
  exact ⟨cardDef_45 g M, aux_lt_lem_262 hl.1, fun Γ k f hΓ hf => of_subgroup_complex_lem_3 hL2 h_step_6398 hA2 hl hΓ hf,
    fun k P hP => aux_lem_11544 hL2 hA2 h_step_19113 hl k P hP⟩
