import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Metric

variable {g : ℕ}

private lemma combinatorics_graph_eq_lem_948 (v : complexAnalyticDef_90 g) (i j : Fin g) : sym v j i = sym v i j := by
  unfold sym
  simp only [of_apply]
  split_ifs with h₁ h₂ h₂
  · have := le_antisymm h₁ h₂
    subst this
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h₂) h₁

private lemma norm_le_lem_950 (v : complexAnalyticDef_90 g) (i j : Fin g) : ‖sym v i j‖ ≤ ‖v‖ := by
  unfold sym
  simp only [of_apply]
  split_ifs <;> exact norm_le_pi_norm v _

private lemma combinatorics_graph_eq_lem_3900 (v z : complexAnalyticDef_90 g) (t : ℂ) (i j : Fin g) :
    sym (v + t • z) i j = sym v i j + t * sym z i j := by
  unfold sym
  simp only [of_apply]
  split_ifs <;> simp

private lemma abs_sum_le_of_matrix_lem_26 (B : Matrix (Fin g) (Fin g) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ i j, |B i j| ≤ ε) (m : Fin g → ℝ) : |m ⬝ᵥ (B *ᵥ m)| ≤ g * ε * (m ⬝ᵥ m) := by
  have key : ∀ i j, |m i * (B i j * m j)| ≤ ε * ((m i * m i + m j * m j) / 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : |m i| * |m j| ≤ (m i * m i + m j * m j) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), abs_mul_abs_self (m i), abs_mul_abs_self (m j)]
    calc |m i| * (|B i j| * |m j|) = |B i j| * (|m i| * |m j|) := by ring
      _ ≤ ε * ((m i * m i + m j * m j) / 2) :=
        mul_le_mul (hB i j) h2 (by positivity) hε
  calc |m ⬝ᵥ (B *ᵥ m)| = |∑ i, ∑ j, m i * (B i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (B i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin g, ∑ j : Fin g, ε * ((m i * m i + m j * m j) / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = g * ε * (m ⬝ᵥ m) := by
        simp only [dotProduct, ← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
        ring

private lemma combinatorics_graph_lt_lem_762 {v : complexAnalyticDef_90 g} {X : ℝ} (hX : 0 < X) (h : MatrixLinearNs466 v X) : v ∈ ArtinGaloisNs2080 g := by
  refine ⟨IsSymm.ext fun i j => combinatorics_graph_eq_lem_948 v i j, posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩⟩
  · ext i j
    simp [conjTranspose_apply, combinatorics_graph_eq_lem_948 v i j]
  · intro m hm
    have hpos : 0 < m ⬝ᵥ m := by
      have h0 : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
      exact lt_of_le_of_ne h0 (Ne.symm fun h0 => hm (dotProduct_self_eq_zero.mp h0))
    have := h.2 m
    rw [star_trivial]
    by_contra hq
    nlinarith [not_lt.mp hq]

private lemma combinatorics_graph_prop_of_norm_lem_10 {v z : complexAnalyticDef_90 g} {X : ℝ} {t : ℂ} (hX : 1 ≤ X) (core_arithmetic_eq_lem_15176 : MatrixLinearNs466 v X)
    (ht : ‖t‖ * (X * ((2 * g + 2) * ‖z‖ + 1)) ≤ 1) : MatrixLinearNs466 (v + t • z) (2 * X) := by
  have h_step_hyp_61424 : 0 ≤ X := zero_le_one.trans hX
  have htX : 0 ≤ ‖t‖ * X := by positivity
  have ha : 0 ≤ ‖t‖ * ‖z‖ := by positivity
  have hε : ‖t‖ * ‖z‖ * X * (2 * g + 2) ≤ 1 := by
    have : 0 ≤ ‖t‖ * X * ((2 * g + 2) * ‖z‖) := by positivity
    nlinarith
  refine ⟨fun p => ?_, fun m => ?_⟩
  · have hp : ‖t‖ * ‖z p‖ ≤ ‖t‖ * ‖z‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm z p) (norm_nonneg t)
    have ha' : ‖t‖ * ‖z‖ ≤ X := by
      have : 0 ≤ (g : ℝ) * (‖t‖ * ‖z‖ * X) := by positivity
      nlinarith
    calc ‖(v + t • z) p‖ = ‖v p + t * z p‖ := rfl
      _ ≤ ‖v p‖ + ‖t‖ * ‖z p‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ X + ‖t‖ * ‖z‖ := add_le_add (core_arithmetic_eq_lem_15176.1 p) hp
      _ ≤ 2 * X := by linarith
  · set B : Matrix (Fin g) (Fin g) ℝ := of fun i j => im (t * sym z i j)
    have hQ : m ⬝ᵥ ((sym (v + t • z)).map im *ᵥ m) =
        m ⬝ᵥ ((sym v).map im *ᵥ m) + m ⬝ᵥ (B *ᵥ m) := by
      rw [← dotProduct_add, ← add_mulVec]
      congr 2
      ext i j
      simp [B, combinatorics_graph_eq_lem_3900]
    have hB : ∀ i j, |B i j| ≤ ‖t‖ * ‖z‖ := fun i j =>
      (abs_im_le_norm _).trans ((norm_mul t _).trans_le
        (mul_le_mul_of_nonneg_left (norm_le_lem_950 z i j) (norm_nonneg t)))
    have hE := abs_sum_le_of_matrix_lem_26 B ha hB m
    have hmm : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have h3 : 2 * X * g * (‖t‖ * ‖z‖) ≤ 1 := by
      have : 0 ≤ 2 * (‖t‖ * ‖z‖ * X) := by positivity
      nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hmm
    have h5 := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * X)
    have core_arithmetic_eq_lem_23628 := neg_abs_le (m ⬝ᵥ (B *ᵥ m))
    have h1 := core_arithmetic_eq_lem_15176.2 m
    rw [hQ]
    nlinarith

private lemma CombinatoricsGraphNs754.witt_subspace_exists_lem_6 {F : complexAnalyticDef_90 g → ℂ} (hF : CombinatoricsGraphNs754 F) : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
    ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 1 ≤ X → MatrixLinearNs466 v X → ‖F v‖ ≤ C * X ^ n := by
  obtain ⟨C, n, h⟩ := hF.2
  exact ⟨|C|, n, abs_nonneg C, fun v core_arithmetic_eq_lem_15176 X hX hs =>
    (h v core_arithmetic_eq_lem_15176 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

private lemma CombinatoricsGraphNs754.const (c : ℂ) : CombinatoricsGraphNs754 fun _ : complexAnalyticDef_90 g => c :=
  ⟨analyticOnNhd_const, ‖c‖, 0, fun _ _ _ _ _ => by simp⟩

private lemma CombinatoricsGraphNs754.artinGaloisDef_50 (p : complexAnalyticDef_106 g) : CombinatoricsGraphNs754 fun v : complexAnalyticDef_90 g => v p :=
  ⟨fun v _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 g => ℂ) p).analyticAt v, 1, 1,
    fun _ _ X _ hs => by simpa using hs.1 p⟩

private lemma CombinatoricsGraphNs754.add {F G : complexAnalyticDef_90 g → ℂ} (hF : CombinatoricsGraphNs754 F) (hG : CombinatoricsGraphNs754 G) : CombinatoricsGraphNs754 (F + G) := by
  obtain ⟨C, n, hC, h⟩ := hF.witt_subspace_exists_lem_6
  obtain ⟨D, k, hD, h'⟩ := hG.witt_subspace_exists_lem_6
  refine ⟨hF.1.add hG.1, C + D, n + k, fun v core_arithmetic_eq_lem_15176 X hX hs => ?_⟩
  have h1 : X ^ n ≤ X ^ (n + k) := pow_le_pow_right₀ hX (by omega)
  have h2 : X ^ k ≤ X ^ (n + k) := pow_le_pow_right₀ hX (by omega)
  calc ‖(F + G) v‖ ≤ ‖F v‖ + ‖G v‖ := norm_add_le _ _
    _ ≤ C * X ^ n + D * X ^ k := add_le_add (h v core_arithmetic_eq_lem_15176 X hX hs) (h' v core_arithmetic_eq_lem_15176 X hX hs)
    _ ≤ C * X ^ (n + k) + D * X ^ (n + k) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (C + D) * X ^ (n + k) := by ring

private lemma CombinatoricsGraphNs754.mul {F G : complexAnalyticDef_90 g → ℂ} (hF : CombinatoricsGraphNs754 F) (hG : CombinatoricsGraphNs754 G) : CombinatoricsGraphNs754 (F * G) := by
  obtain ⟨C, n, hC, h⟩ := hF.witt_subspace_exists_lem_6
  obtain ⟨D, k, hD, h'⟩ := hG.witt_subspace_exists_lem_6
  refine ⟨hF.1.mul hG.1, C * D, n + k, fun v core_arithmetic_eq_lem_15176 X hX hs => ?_⟩
  calc ‖(F * G) v‖ = ‖F v‖ * ‖G v‖ := norm_mul _ _
    _ ≤ (C * X ^ n) * (D * X ^ k) :=
      mul_le_mul (h v core_arithmetic_eq_lem_15176 X hX hs) (h' v core_arithmetic_eq_lem_15176 X hX hs) (norm_nonneg _) (by positivity)
    _ = C * D * X ^ (n + k) := by ring

private lemma CombinatoricsGraphNs754.deriv_eq_lem {F : complexAnalyticDef_90 g → ℂ} (hF : CombinatoricsGraphNs754 F) (z : complexAnalyticDef_90 g) :
    CombinatoricsGraphNs754 fun v => fderiv ℂ F v z := by
  obtain ⟨C, n, hC, h⟩ := hF.witt_subspace_exists_lem_6
  set K : ℝ := (2 * g + 2) * ‖z‖ + 1
  have hK0 : 0 < K := by positivity
  refine ⟨fun v core_arithmetic_eq_lem_15176 =>
    ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (hF.1.fderiv v core_arithmetic_eq_lem_15176), C * 2 ^ n * K, n + 1,
    fun v core_arithmetic_eq_lem_15176 X hX hs => ?_⟩
  have h_step_hyp_61424 : 0 < X := zero_lt_one.trans_le hX
  set r : ℝ := 1 / (X * K) with h_step_hyp_7974
  have hr : 0 < r := by positivity
  have hmem : ∀ t ∈ closedBall (0 : ℂ) r, MatrixLinearNs466 (v + t • z) (2 * X) ∧ v + t • z ∈ ArtinGaloisNs2080 g := by
    intro t ht
    rw [mem_closedBall_zero_iff, h_step_hyp_7974, le_div_iff₀ (by positivity)] at ht
    have hs' := combinatorics_graph_prop_of_norm_lem_10 hX hs ht
    exact ⟨hs', combinatorics_graph_lt_lem_762 (by linarith) hs'⟩
  set f : ℂ → ℂ := fun t => F (v + t • z)
  have hd : DifferentiableOn ℂ f (closedBall 0 r) := fun t ht =>
    ((hF.1 _ (hmem t ht).2).differentiableAt.comp t
      ((differentiableAt_const v).add (differentiableAt_id.smul_const z))).differentiableWithinAt
  have polynomial_rings_eq_lem_148 : DiffContOnCl ℂ f (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball (0 : ℂ) hr.ne']
  have hbound : ∀ t ∈ sphere (0 : ℂ) r, ‖f t‖ ≤ C * (2 * X) ^ n := fun t ht =>
    h _ (hmem t (sphere_subset_closedBall ht)).2 (2 * X) (by linarith)
      (hmem t (sphere_subset_closedBall ht)).1
  have diff_deriv_eq_lem_12 : deriv f 0 = _root_.fderiv ℂ F v z := by
    have h1 : HasDerivAt (fun t : ℂ => v + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v
    have h2 : HasFDerivAt F (_root_.fderiv ℂ F v) (v + (0 : ℂ) • z) := by
      rw [zero_smul, add_zero]
      exact (hF.1 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).deriv
  calc ‖_root_.fderiv ℂ F v z‖ = ‖deriv f 0‖ := by rw [diff_deriv_eq_lem_12]
    _ ≤ C * (2 * X) ^ n / r := norm_deriv_le_of_forall_mem_sphere_norm_le hr polynomial_rings_eq_lem_148 hbound
    _ = C * 2 ^ n * K * X ^ (n + 1) := by
      rw [h_step_hyp_7974]
      field_simp
      ring

theorem combinatorics_graph_eq_lem_986 : IsComplexAnalyticEqPred334 := fun _ _ =>
  ⟨{ carrier := {F | CombinatoricsGraphNs754 F}
     mul_mem' := fun hF hG => hF.mul hG
     add_mem' := fun hF hG => hF.add hG
     algebraMap_mem' := fun c => CombinatoricsGraphNs754.const c },
    fun _ => Iff.rfl, CombinatoricsGraphNs754.artinGaloisDef_50, fun _ hF z => hF.deriv_eq_lem z⟩

end MatrixLinearNs2372.MatrixLinearNs1428
