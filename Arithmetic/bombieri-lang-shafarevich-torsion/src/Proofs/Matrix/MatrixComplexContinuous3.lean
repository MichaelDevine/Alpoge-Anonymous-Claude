import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
variable {g : ℕ}

private lemma of_matrix_sum_lem_2 {y : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hy : y.IsSymm)
    (hε : 0 < ε) (h : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) : y.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hy
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hs : 0 < ∑ j, x j ^ 2 :=
      lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos hε hs) (h x)

private lemma sqrt_sum_eq_of_matrix_lem (y : Matrix (Fin g) (Fin g) ℝ) {m : Fin g → ℝ}
    (hm : 0 < ∑ i, m i ^ 2) :
    ∑ i, ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) i ^ 2 = 1 ∧
      m ⬝ᵥ y *ᵥ m = (∑ i, m i ^ 2) *
        (((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m) ⬝ᵥ y *ᵥ ((Real.sqrt (∑ j, m j ^ 2))⁻¹ • m)) := by
  have hsq : (Real.sqrt (∑ j, m j ^ 2))⁻¹ ^ 2 = (∑ j, m j ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hm.le]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hsq]
    exact inv_mul_cancel₀ hm.ne'
  · have key : (Real.sqrt (∑ j, m j ^ 2))⁻¹ * (Real.sqrt (∑ j, m j ^ 2))⁻¹ = (∑ j, m j ^ 2)⁻¹ := by
      rw [← sq, hsq]
    have hinv : (∑ j, m j ^ 2) * (∑ j, m j ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linear_combination (-((∑ j, m j ^ 2) * (m ⬝ᵥ y *ᵥ m))) * key - (m ⬝ᵥ y *ᵥ m) * hinv

private lemma sum_le_of_compact_lem {K : Set (aux_sym_3628 g)} (hK : IsCompact K)
    (hpos : ∀ τ ∈ K, (τ.map im).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ K, ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m := by
  set S : Set (Fin g → ℝ) := {m | ∑ i, m i ^ 2 = 1}
  have hS : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin g → ℝ)) (r := 1)).subset fun m hm => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      calc m i ^ 2 ≤ ∑ j, m j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (m j)) (Finset.mem_univ i)
        _ = 1 := hm
  set F : aux_sym_3628 g × (Fin g → ℝ) → ℝ := fun p => p.2 ⬝ᵥ p.1.map im *ᵥ p.2
  have hF : Continuous F := by
    simp only [F, dotProduct, mulVec, Matrix.map_apply]
    fun_prop
  have aux_sym_6647 : ∀ m : Fin g → ℝ, ¬ 0 < ∑ i, m i ^ 2 → m = 0 := by
    intro m hm
    have h0 : ∑ i, m i ^ 2 = 0 :=
      le_antisymm (not_lt.mp hm) (Finset.sum_nonneg fun i _ => sq_nonneg (m i))
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (m j)).mp h0 i (Finset.mem_univ i))
  by_cases aux_sym_8036 : (K ×ˢ S).Nonempty
  · obtain ⟨p, hp, aux_sym_2099⟩ := (hK.prod hS).exists_isMinOn aux_sym_8036 hF.continuousOn
    refine ⟨F p, ?_, fun τ hτ m => ?_⟩
    · have hp2 : p.2 ≠ 0 := by
        intro h
        have := hp.2
        simp [S, h] at this
      have := (posDef_iff_dotProduct_mulVec.mp (hpos p.1 hp.1)).2 hp2
      simpa [F, star_trivial] using this
    · by_cases hm : 0 < ∑ i, m i ^ 2
      · obtain ⟨hu, he⟩ := sqrt_sum_eq_of_matrix_lem (τ.map im) hm
        have hle : F p ≤ F (τ, _) := aux_sym_2099 (Set.mk_mem_prod hτ hu)
        rw [he, mul_comm]
        exact mul_le_mul_of_nonneg_left hle hm.le
      · simp [aux_sym_6647 m hm]
  · refine ⟨1, one_pos, fun τ hτ m => ?_⟩
    by_cases hm : 0 < ∑ i, m i ^ 2
    · exact absurd ⟨(τ, _), Set.mk_mem_prod hτ (sqrt_sum_eq_of_matrix_lem (τ.map im) hm).1⟩ aux_sym_8036
    · simp [aux_sym_6647 m hm]

private lemma sum_le_of_matrix_lem_12 {y y' : Matrix (Fin g) (Fin g) ℝ} {ε : ℝ} (hε : 0 < ε)
    (hy : ∀ m : Fin g → ℝ, ε * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (h_step_42453 : ∀ i j, |y' i j - y i j| ≤ ε / (2 * (g + 1))) :
    ∀ m : Fin g → ℝ, ε / 2 * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y' *ᵥ m := by
  intro m
  set δ := ε / (2 * (g + 1))
  have hδ : 0 ≤ δ := by positivity
  have h1 : |m ⬝ᵥ (y' - y) *ᵥ m| ≤ ∑ i, ∑ j, δ * ((m i ^ 2 + m j ^ 2) / 2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, Matrix.sub_apply]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc |m i| * (|y' i j - y i j| * |m j|) = |y' i j - y i j| * (|m i| * |m j|) := by ring
      _ ≤ δ * ((m i ^ 2 + m j ^ 2) / 2) :=
        mul_le_mul (h_step_42453 i j) h2 (by positivity) hδ
  have h2 : ∑ i : Fin g, ∑ j : Fin g, δ * ((m i ^ 2 + m j ^ 2) / 2) =
      δ * g * ∑ i, m i ^ 2 := by
    simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    ring
  have h3 : δ * g ≤ ε / 2 := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs : 0 ≤ ∑ i, m i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (m i)
  have e : m ⬝ᵥ y' *ᵥ m = m ⬝ᵥ y *ᵥ m + m ⬝ᵥ (y' - y) *ᵥ m := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  nlinarith [hy m, neg_abs_le (m ⬝ᵥ (y' - y) *ᵥ m), mul_le_mul_of_nonneg_right h3 hs]

private def auxDef_12 (B : Matrix (Fin g) (Fin g) ℤ) : AuxNs196 g ℤ := fromBlocks 1 B 0 1

private lemma mem_of_matrix_lem_13 {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) :
    auxDef_12 B ∈ symplecticGroup (Fin g) ℤ := by
  rw [auxDef_12, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simpa using hB.eq

private lemma complex_eq_of_matrix_lem_90 (B : Matrix (Fin g) (Fin g) ℤ) (τ : aux_sym_3628 g) :
    aux_sym_47 (auxDef_12 B) τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den (auxDef_12 B) τ = 1 := by
  have hd : den (auxDef_12 B) τ = 1 := by
    simp [den, auxDef_12, fromBlocks_map, Matrix.map_one]
  refine ⟨?_, hd⟩
  rw [aux_sym_47, hd]
  simp [auxDef_12, fromBlocks_map, Matrix.map_one]

private lemma aux_lem_7892 {c c' : ℝ} {τ : aux_sym_3628 g} (hc' : 0 < c') (hle : c' ≤ c)
    (h : AuxNs143 c τ) : AuxNs143 c' τ := by
  obtain ⟨hs, hd, ho, hq, hr⟩ := h
  refine ⟨hs, fun i => hle.trans (hd i), fun i j => ?_, fun m => ?_, hr⟩
  · exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (ho i j)
  · refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (hq m)
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hc'.le.trans hle).trans (hd i)) (sq_nonneg _)

private lemma compact_le_lem_4 (c R : ℝ) (hc : 0 < c) :
    IsCompact {τ : aux_sym_3628 g | AuxNs143 c τ ∧ sumDef_219 τ ≤ R} := by
  set T : Set (aux_sym_3628 g) := {τ | (∀ i j, τ j i = τ i j) ∧ (∀ i, c ≤ (τ i i).im) ∧
      (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
      (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧
      (∀ i j, |(τ i j).re| ≤ 1 / 2) ∧ sumDef_219 τ ≤ R} with hT
  have hST : {τ : aux_sym_3628 g | AuxNs143 c τ ∧ sumDef_219 τ ≤ R} = T := by
    ext τ
    constructor
    · rintro ⟨⟨hs, h1, h2, h3, h4⟩, hR⟩
      exact ⟨hs.1.apply, h1, h2, h3, h4, hR⟩
    · rintro ⟨hs, h1, h2, h3, h4, hR⟩
      have hsymm : τ.IsSymm := IsSymm.ext hs
      refine ⟨⟨⟨hsymm, of_matrix_sum_lem_2 (hsymm.map _) (mul_pos hc hc) fun m => ?_⟩,
        h1, h2, h3, h4⟩, hR⟩
      refine le_trans ?_ (h3 m)
      rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc.le
      exact mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
  have he : ∀ i j, Continuous fun τ : aux_sym_3628 g => τ i j := continuous_id.matrix_elem
  have hclosed : IsClosed T := by
    simp only [hT, Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (he j i) (he i j)).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun m => isClosed_le ?_ ?_).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (he i i))
        continuous_const))))))
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_im.comp (he i i)).mul continuous_const)
    · simp only [dotProduct, mulVec, Matrix.map_apply]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetSum _ fun j _ => (Complex.continuous_im.comp (he i j)).mul continuous_const)
  have aux_sym_903 : T ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) := by
    rintro τ ⟨-, h1, h2, -, h4, hR⟩
    refine Set.mem_univ_pi.2 fun i => Set.mem_univ_pi.2 fun j => mem_closedBall_zero_iff.2 ?_
    have hii : (τ i i).im ≤ R :=
      le_trans (Finset.single_le_sum (fun k _ => hc.le.trans (h1 k)) (Finset.mem_univ i)) hR
    have aux_sym_6739 : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (h2 i j).trans hii
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) aux_sym_6739)
  rw [hST]
  exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) _).of_isClosed_subset hclosed aux_sym_903

private def matrixDef_94 (B : Fin g → Fin g → ℤ) : aux_sym_5458 g :=
  if h : (Matrix.of B).IsSymm then ⟨auxDef_12 (Matrix.of B), mem_of_matrix_lem_13 h⟩ else 1

private lemma norm_le_lem_267 {K : Set (aux_sym_3628 g)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ K, ∀ i j, ‖τ i j‖ ≤ M := by
  have h : ∀ i j, ∃ C : ℝ, ∀ τ ∈ K, ‖τ i j‖ ≤ C := fun i j =>
    hK.exists_bound_of_continuousOn (by fun_prop : Continuous fun τ : aux_sym_3628 g => τ i j).continuousOn
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, by positivity, fun τ hτ i j => ?_⟩
  calc ‖τ i j‖ ≤ |C i j| := (hC i j τ hτ).trans (le_abs_self _)
    _ ≤ ∑ j', |C i j'| :=
      Finset.single_le_sum (f := fun j' => |C i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |C i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |C i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma finset_lt_of_compact_lem (K : Set (aux_sym_3628 g)) (hKs : K ⊆ aux_sym_5808 g) (hK : IsCompact K) :
    ∃ (c : ℝ) (G : Finset (aux_sym_5458 g)), 0 < c ∧ ∀ τ ∈ K, ∃ γ ∈ G, AuxNs143 c (aux_sym_47 γ.1 τ) := by
  obtain ⟨ε, hε, aux_sym_8976⟩ := sum_le_of_compact_lem hK fun τ hτ => (hKs hτ).2
  obtain ⟨M, hM, aux_sym_7917⟩ := norm_le_lem_267 hK
  set N : ℤ := (⌈M⌉₊ : ℤ) + 1
  set c : ℝ := ε / (M + 1)
  have hM1 : 0 < M + 1 := by linarith
  have hc : 0 < c := div_pos hε hM1
  have h_step_37971 : c ≤ ε := div_le_self hε.le (by linarith)
  have hcM : c * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM1]
    nlinarith
  refine ⟨c, (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-N) N).image
    matrixDef_94, hc, fun τ hτ => ?_⟩
  have hsymm : τ.IsSymm := (hKs hτ).1
  set B : Fin g → Fin g → ℤ := fun i j => -round (τ i j).re
  have hB : (Matrix.of B).IsSymm := by
    ext i j
    have := congrFun (congrFun hsymm i) j
    simp only [Matrix.transpose_apply] at this
    simp [B, Matrix.transpose_apply, this]
  have hγ : (matrixDef_94 B).1 = auxDef_12 (Matrix.of B) := by
    simp [matrixDef_94, hB]
  refine ⟨matrixDef_94 B, Finset.mem_image.2 ⟨B, ?_, rfl⟩, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j
    have h1 := abs_sub_round (τ i j).re
    have h2 : |(τ i j).re| ≤ M := (abs_re_le_norm _).trans (aux_sym_7917 τ hτ i j)
    have h3 : |((round (τ i j).re : ℤ) : ℝ)| ≤ M + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub ((round (τ i j).re : ℤ) : ℝ) (τ i j).re
      rw [abs_sub_comm] at this
      linarith
    have h4 : M + 1 / 2 ≤ (N : ℝ) := by
      have := Nat.le_ceil M
      simp only [N, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    have h5 : |round (τ i j).re| ≤ N := by
      exact_mod_cast h3.trans h4
    rw [abs_le] at h5
    simp only [B]
    constructor <;> linarith
  · rw [hγ, (complex_eq_of_matrix_lem_90 _ τ).1]
    have aux_sym_6739 : (τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)).map im = τ.map im := by
      ext i j
      simp
    have hy : ∀ i, ε ≤ (τ i i).im := by
      intro i
      have := aux_sym_8976 τ hτ (Pi.single i 1)
      simpa [Pi.single_apply, Matrix.mulVec, dotProduct] using this
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact hsymm.add (hB.map _)
    · rw [aux_sym_6739]
      exact (hKs hτ).2
    · intro i
      simpa using h_step_37971.trans (hy i)
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_im, intCast_im,
        add_zero]
      have : |(τ i j).im| ≤ M := (abs_im_le_norm _).trans (aux_sym_7917 τ hτ i j)
      calc c * |(τ i j).im| ≤ c * M := mul_le_mul_of_nonneg_left this hc.le
        _ ≤ ε := hcM
        _ ≤ (τ i i).im := hy i
    · intro m
      rw [aux_sym_6739]
      have hd : ∀ i, (τ i i).im ≤ M := fun i =>
        (le_abs_self _).trans ((abs_im_le_norm _).trans (aux_sym_7917 τ hτ i i))
      calc c * ∑ i, ((τ + (Matrix.of B).map (Int.cast : ℤ → ℂ)) i i).im * m i ^ 2
          = c * ∑ i, (τ i i).im * m i ^ 2 := by simp
        _ ≤ c * ∑ i, M * m i ^ 2 := by
          gcongr with i
          exact hd i
        _ = c * M * ∑ i, m i ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ ε * ∑ i, m i ^ 2 := by gcongr
        _ ≤ m ⬝ᵥ τ.map im *ᵥ m := aux_sym_8976 τ hτ m
    · intro i j
      simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, add_re, B, Int.cast_neg,
        neg_re, intCast_re]
      rw [← sub_eq_add_neg]
      exact abs_sub_round _

private lemma compact_mem_lem_2 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) :
    ∃ O K : Set (aux_sym_3628 g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ aux_sym_5808 g ∧ O ∩ aux_sym_5808 g ⊆ K := by
  obtain ⟨ε, hε, aux_sym_8976⟩ := sum_le_of_compact_lem (K := {τ}) isCompact_singleton
    (fun σ hσ => by rw [Set.mem_singleton_iff.mp hσ]; exact hτ.2)
  set δ : ℝ := ε / (2 * (g + 1))
  have h_step_4630 : 0 < δ := by positivity
  have h_step_40667 : ∀ i j, Continuous fun σ : aux_sym_3628 g => σ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine ⟨{σ | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ},
    {σ | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} ∩ {σ | σ.IsSymm}, ?_, ?_, ?_, ?_, ?_⟩
  · have : {σ : aux_sym_3628 g | ∀ i j, σ i j ∈ Metric.ball (τ i j) δ} =
        ⋂ i, ⋂ j, (fun σ : aux_sym_3628 g => σ i j) ⁻¹' Metric.ball (τ i j) δ := by
      ext σ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage (h_step_40667 i j)
  · intro i j
    simpa using h_step_4630
  · refine IsCompact.inter_right ?_ ?_
    · have aux_sym_903 : IsCompact (Set.pi Set.univ fun i : Fin g =>
          Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) :=
        isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
      have heq : {σ : aux_sym_3628 g | ∀ i j, σ i j ∈ Metric.closedBall (τ i j) δ} =
          (Set.pi Set.univ fun i : Fin g =>
            Set.pi Set.univ fun j : Fin g => Metric.closedBall (τ i j) δ) := by
        ext σ
        exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
      rw [heq]
      exact aux_sym_903
    · exact isClosed_eq (continuous_id.matrix_transpose) continuous_id
  · rintro σ ⟨hball, hsymm⟩
    refine ⟨hsymm, of_matrix_sum_lem_2 (hsymm.map im) (half_pos hε)
      (sum_le_of_matrix_lem_12 hε (aux_sym_8976 τ rfl) fun i j => ?_)⟩
    have h := hball i j
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    simp only [Matrix.map_apply, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  · rintro σ ⟨hball, hσ⟩
    exact ⟨fun i j => Metric.ball_subset_closedBall (hball i j), hσ.1⟩

theorem aux_lem_18559 : aux_sym_6087 := fun _ =>
  ⟨fun B hB => ⟨⟨auxDef_12 B, mem_of_matrix_lem_13 hB⟩, complex_eq_of_matrix_lem_90 B⟩,
    fun _ _ _ hc' hle h => aux_lem_7892 hc' hle h,
    fun c R hc => compact_le_lem_4 c R hc,
    fun K hKs hK => finset_lt_of_compact_lem K hKs hK,
    fun τ hτ => compact_mem_lem_2 τ hτ⟩

end aux_sym_9078
