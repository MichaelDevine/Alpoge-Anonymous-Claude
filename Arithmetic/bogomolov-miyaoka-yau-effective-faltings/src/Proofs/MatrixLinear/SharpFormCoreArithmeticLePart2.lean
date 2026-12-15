module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

private lemma core_arithmetic_le_lem_6308 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma polynomial_rings_le_lem_1326 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma matrix_linear_le_lem_2212 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : sumDef_256 a k ≤ sumDef_256 a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma matrix_linear_le_lem_1938 (a : ℕ) : sumDef_256 a 3 + sumDef_256 a 2 ≤ sumDef_256 a 5 := by
  unfold sumDef_256
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma matrix_linear_prop_lem_1478 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (ha : a ≤ L') (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) : 𝒢.SchemesCurvesNs180 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (core_arithmetic_le_lem_6308 (by have := h.2.2.1; omega) (polynomial_rings_le_lem_1326 hle) hS)⟩

private lemma artin_galois_eq_zero_lem_6 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [Arithmetic2.V.CoreArithmeticNs62.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma tensor_liouville_eq_zero_lem_2 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [Arithmetic2.V.CoreArithmeticNs62.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma matrix_linear_eq_zero_of_submodule_lem_2 {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def matrixLinearDef_316 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma sum_eq_lem_924 {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ matrixLinearDef_316 col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, matrixLinearDef_316, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma matrix_linear_eq_of_inj_lem_4 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : matrixLinearDef_316 col x (col t) = x t := by
  unfold matrixLinearDef_316
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma matrix_linear_eq_zero_lem_1698 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : matrixLinearDef_316 col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma matrix_linear_eq_of_inj_lem_52 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    matrixLinearDef_316 col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact matrix_linear_eq_of_inj_lem_4 hcol _ t
  · rw [matrix_linear_eq_zero_lem_1698 col _ hl, hz l hl]

private lemma convex_measure_exists_lem_112 {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, h_mem_hyp_2074, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp h_lin_indep_hyp_58)).ne_zero

private lemma det_eq_of_matrix_lem_28 {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (artinGaloisDef_324 : Fin m → k)
    (hc : B.submatrix id I *ᵥ artinGaloisDef_324 = -fun r => B r l₀) (diff_det_eq_of_matrix_lem_6 : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    artinGaloisDef_324 i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ artinGaloisDef_324) = (B.submatrix id I).det • artinGaloisDef_324 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma log_height_det_le_of_matrix_lem {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ logHeightSubmoduleDetDef B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem matrix_linear_le_lem_648 : IsMatrixLinearEqPred1384 := by
  intro h_step_hyp_4060 h_step_hyp_9506 hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 h_ne_hyp_46 hF hΨ hH heq coeff_ne_zero_of_val_lem
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have h_lt_hyp_154 : a ≤ L := hR.2.1
  have hc : L + sumDef_256 a 3 + sumDef_256 a 2 ≤ L + sumDef_256 a 5 := by have := matrix_linear_le_lem_1938 a; omega
  have h_step_hyp_53540 : 𝒢.SchemesCurvesNs180 a X L 4 :=
    matrix_linear_prop_lem_1478 hR h_lt_hyp_154 (by have := matrix_linear_le_lem_2212 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 3) 2 := matrix_linear_prop_lem_1478 hR (by omega) hc
  obtain ⟨h_le_hyp_15188, m, ℓ, hlen, h_submodule_mem_hyp_28, hind, h_submodule_hyp_24⟩ := hIB 𝒢 a X L j κ ν v Ψ h_step_hyp_53540 hν h_ne_hyp_46.le hF hΨ
  obtain ⟨h_step_hyp_44206, h_le_hyp_122, -⟩ := h_step_hyp_9506 ℚ 𝒢 a X (L + sumDef_256 a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.MatrixLinearNs2330 X L' f → 𝒢.MatrixLinearNs2330 X L'' f :=
    fun {L' L''} f h1 h2 => (h_step_hyp_4060 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := (h_step_hyp_4060 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have witt_subspace_eq_zero_lem_174 : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) 0 := by
    simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 0 hR.1 h_lt_hyp_154 hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [mvpolyPolySuppDef_48]⟩
  have matrix_linear_le_lem_796 : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) 1 := by
    simpa using matrix_linear_eq_of_mvpoly_poly_lem_444 1 hR.1 h_lt_hyp_154 hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [mvpolyPolySuppDef_48] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + sumDef_256 a 1 ≤ L + sumDef_256 a 3 := by have := matrix_linear_le_lem_2212 a (show 1 ≤ 3 by norm_num); omega
  have h_norm_lt_hyp_10 : L + sumDef_256 a 1 ≤ L + sumDef_256 a 5 := by have := matrix_linear_le_lem_2212 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => submoduleDef_156 v (ℓ i) (Ψ l)
  have h_step_hyp_28440 : ∀ i l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (R i l) := fun i l => h_le_hyp_15188 (ℓ i) (hlen i).le l
  let ComplexAnalyticNs166 : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have h_submodule_hyp_26 : Submodule.span ℚ (Set.range ComplexAnalyticNs166.row) = 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j := h_submodule_hyp_24
  have h_lin_indep_hyp_116 : LinearIndependent ℚ ComplexAnalyticNs166.row := hind
  have h_finrank_hyp_50 : Module.finrank ℚ (𝒢.IsSubmoduleAbsExistsPred70 v Ψ j) = m := by
    rw [← h_submodule_hyp_26, finrank_span_eq_card h_lin_indep_hyp_116, Fintype.card_fin]
  have h_submodule_hyp_38 : Submodule.span 𝒢.K (Set.range R.row) = IsSubmoduleAbsExistsPred20 v Ψ j := h_submodule_mem_hyp_28
  obtain ⟨m', B, h_step_hyp_14088, h_step_hyp_9478, h_mvpoly_poly_ne_zero_hyp⟩ := hH
  obtain rfl : m = m' := by rw [← h_finrank_hyp_50, ← h_step_hyp_9478, finrank_span_eq_card h_step_hyp_14088, Fintype.card_fin]
  obtain ⟨I, h_inj_hyp_222, h_step_hyp_61400⟩ := convex_measure_exists_lem_112 B h_step_hyp_14088
  have h_lt_hyp_2150 : m < card ν := by
    have := Submodule.finrank_lt coeff_ne_zero_of_val_lem
    rwa [h_finrank_hyp_50, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (h_inj_hyp_222 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have h_step_hyp_34452 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have h_step_hyp_54094 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have h_step_hyp_1040 : ∀ r t, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (M r t) := by
    rintro (_ | k) t
    · rw [h_step_hyp_54094]
      split_ifs
      · exact hmono _ h13 matrix_linear_le_lem_796
      · exact hmono _ h13 witt_subspace_eq_zero_lem_174
    · exact h_step_hyp_28440 k (col t)
  have h_step_hyp_41814 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, h_step_hyp_40594, h_step_hyp_43262⟩ := h_le_hyp_122 (Option (Fin m)) M h_step_hyp_41814 h_step_hyp_1040
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have h_step_hyp_46294 : ∀ k t, N (some k) t = ComplexAnalyticNs166 k (col t) := fun _ _ => rfl
  have h_step_hyp_40696 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [h_step_hyp_54094]
    split_ifs
    · exact tensor_liouville_eq_zero_lem_2 𝒢
    · exact artin_galois_eq_zero_lem_6 𝒢
  have h_step_hyp_36826 : ∀ x : ν → ℚ, (∀ k, ComplexAnalyticNs166 k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine matrix_linear_eq_zero_of_submodule_lem_2 (u := ComplexAnalyticNs166.row) hx ?_
    rw [h_submodule_hyp_26, ← h_step_hyp_9478]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h_step_hyp_61400))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, h_step_hyp_40696] using this
      have hsome : ∀ k, ∑ i, ComplexAnalyticNs166 k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, h_step_hyp_46294, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ matrixLinearDef_316 I (fun i => x (some i)) = 0 :=
        h_step_hyp_36826 _ fun k => by rw [sum_eq_lem_924]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [sum_eq_lem_924] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have h_det_hyp_64 : IsUnit M.det := by
    by_contra diff_det_eq_of_matrix_lem_6
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M diff_det_eq_of_matrix_lem_6
    have h1 : N⁻¹ = 0 := by
      rw [← h_step_hyp_43262, h0]
      ext r t
      simp [artin_galois_eq_zero_lem_6]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have h_le_hyp_6800 : M * M⁻¹ = 1 := mul_nonsing_inv M h_det_hyp_64
  let y : ν → 𝒢.K := matrixLinearDef_316 col fun t => M⁻¹ t none
  let c : ν → ℚ := matrixLinearDef_316 col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, matrix_linear_eq_of_inj_lem_4 hcol]
      rw [← h_step_hyp_43262]
      rfl
    · simp only [y, c, matrix_linear_eq_zero_lem_1698 col _ hl, artin_galois_eq_zero_lem_6]
  have h_le_hyp_2508 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [sum_eq_lem_924]
    have := congr_fun (congr_fun h_le_hyp_6800 (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun h_le_hyp_6800 none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_step_hyp_54094, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (matrix_linear_eq_of_inj_lem_4 hcol _ none).trans this
  have h_step_hyp_4360 : ∀ k, ComplexAnalyticNs166 k ⬝ᵥ c = 0 := by
    intro k
    rw [sum_eq_lem_924]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_step_hyp_40696, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (matrix_linear_eq_of_inj_lem_4 hcol _ none).trans this
  have h_step_hyp_21780 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [h_submodule_hyp_38]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := matrix_linear_eq_zero_of_submodule_lem_2 (u := R.row) h_le_hyp_2508 h_step_hyp_21780
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have h_step_hyp_55052 : ∀ r l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (S r l) := by
      rintro (_ | k') l
      · exact h_le_hyp_15188 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact h_step_hyp_28440 k' l
    have h_eq_hyp_9568 : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← h_submodule_hyp_26]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← h_submodule_hyp_26]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_step_hyp_44206 _ _ S hν h_step_hyp_55052, rank_eq_finrank_span_row, h_eq_hyp_9568, h_finrank_hyp_50]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_step_hyp_44206 _ _ R hν h_step_hyp_28440, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card h_lin_indep_hyp_116).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have diff_deriv_eq_lem_12 : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have h_step_hyp_21172 : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, matrix_linear_eq_zero_lem_1698 col _ hl, map_zero]
    have h_step_hyp_62872 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have h_norm_le_hyp_36 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := matrix_linear_eq_zero_of_submodule_lem_2 h_le_hyp_2508 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [h_le_hyp_2508 k, map_zero]
      have h_eq_hyp_8490 : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h_eq_hyp_8490
    have h_step_hyp_17278 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h_det_hyp_64)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, h_step_hyp_54094, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact h_step_hyp_62872
      · have := h_norm_le_hyp_36 k
        rw [← matrix_linear_eq_of_inj_lem_52 hcol z h_step_hyp_21172, sum_eq_lem_924] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun h_step_hyp_17278 t
    · exact h_step_hyp_21172 l hl
  have h_step_hyp_20236 : ∀ l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from matrix_linear_eq_of_inj_lem_4 hcol _ t]
      exact hmono _ hc (h_step_hyp_40594 t none)
    · rw [show y l = 0 from matrix_linear_eq_zero_lem_1698 col _ hl]
      exact hmono _ h_norm_lt_hyp_10 witt_subspace_eq_zero_lem_174
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := (logHeight_nonneg _).trans h_mvpoly_poly_ne_zero_hyp
  have h_mem_hyp_3966 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := h_step_hyp_36826 c h_step_hyp_4360 r
    rw [← matrix_linear_eq_of_inj_lem_52 hcol c (fun l hl => matrix_linear_eq_zero_lem_1698 col _ hl), sum_eq_lem_924,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have h_eq_hyp_7622 : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact infPlaceFinPlaceDiscrDef
      · change logHeight₁ (c (I i)) ≤ h
        rw [det_eq_of_matrix_lem_28 B I l₀ _ h_mem_hyp_3966 h_step_hyp_61400 i]
        exact (log_height_det_le_of_matrix_lem B I _).trans h_mvpoly_poly_ne_zero_hyp
    · rw [show c l = 0 from matrix_linear_eq_zero_lem_1698 col _ hl, logHeight₁_zero]
      exact infPlaceFinPlaceDiscrDef
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨h_step_hyp_20236 l, h_eq_hyp_7622 l, fun i => diff_deriv_eq_lem_12 i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end Arithmetic2.V.SharpForm
