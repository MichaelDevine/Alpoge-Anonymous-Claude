import Proofs.ArtinGalois.SharpFormLogPrimeEq

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.CompleteVarieties Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace PolynomialRingsNs1420

private lemma core_arithmetic_le_lem_6308 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : ConvexMeasurePermNs X b P) : ConvexMeasurePermNs X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma matrix_linear_prop_lem_1478 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨hs, h_lt_hyp_154, hX, hH⟩ := h
  refine ⟨hs, h_lt_hyp_154.trans hL, hX, fun H h_ne_zero_hyp_280 polynomial_rings_eq_of_mvpoly_poly_lem_560 => hH H h_ne_zero_hyp_280 (core_arithmetic_le_lem_6308 (by omega) ?_ polynomial_rings_eq_of_mvpoly_poly_lem_560)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma polynomial_rings_le_lem_928 (a : ℕ) : sumDef_256 a 4 = sumDef_256 a 2 * sumDef_256 a 2 := by
  unfold sumDef_256; ring

private lemma polynomial_rings_le_lem_294 (a : ℕ) : a + 2 ≤ sumDef_256 a 2 := by
  unfold sumDef_256
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma polynomial_rings_prop_lem_596 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : MvpolyPolySumStruct8)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.SchemesCurvesNs180 a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (core_arithmetic_eq_lem_15176 : ∀ l i, 𝒢.MatrixLinearNs2330 X (L + 2 * sumDef_256 a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.MatrixLinearNs2330 X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.MatrixLinearNs2330 X (L + (Λ.length + 2) * sumDef_256 a 2) (schemesCurvesDef_680 v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := polynomial_rings_le_lem_294 a
    set c := sumDef_256 a 2 with h_step_hyp_53444
    have hk : Λ.length + 3 ≤ c := by omega
    have h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a X (L + (Λ.length + 2) * c) 2 := by
      refine matrix_linear_prop_lem_1478 hr (by omega) ?_
      rw [polynomial_rings_le_lem_928, ← h_step_hyp_53444]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have h_step_hyp_914 : ∀ i, 𝒢.MatrixLinearNs2330 X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (core_arithmetic_eq_lem_15176 l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) h_le_hyp_4028
      (ih (by omega)) h_step_hyp_914
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma polynomial_rings_prop_lem_2002 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : MvpolyPolySumStruct8)
    (h_step_hyp_9506 : IsWittTeichmullerMvpolyEqPred) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.SchemesCurvesNs180 a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.MatrixLinearNs2330 X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.MatrixLinearNs2330 X (L + 2 * sumDef_256 a 2) (matrixSumDef_8 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := polynomial_rings_le_lem_294 a
  have norm_le_lem_480 : 𝒢.SchemesCurvesNs180 a X L 2 := matrix_linear_prop_lem_1478 hr le_rfl (by
    rw [polynomial_rings_le_lem_928]; nlinarith)
  have h_step_hyp_12644 : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 2) 2 := matrix_linear_prop_lem_1478 hr (by omega) (by
    rw [polynomial_rings_le_lem_928]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have h_step_hyp_1538 : ∀ b k, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) norm_le_lem_480 (ht (I k)) fun i => hD b i
  have hinv := ((h_step_hyp_9506 F 𝒢 a X (L + sumDef_256 a 2) h_step_hyp_12644).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) h_step_hyp_1538).2.1 l i
  have zmodDef_48 : matrixSumDef_8 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [matrixSumDef_8, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [zmodDef_48, show L + 2 * sumDef_256 a 2 = L + sumDef_256 a 2 + sumDef_256 a 2 by ring]
  exact hinv

private lemma matrix_linear_prop_of_poly_inj_lem (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end PolynomialRingsNs1420

open PolynomialRingsNs1420 in
theorem polynomial_rings_le_lem_1414 : PolynomialRingsNs1420 := by
  intro hR h_step_hyp_9506 F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => schemesCurvesDef_680 (matrixSumDef_8 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : IsAbsExistsPred330 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (matrix_linear_prop_of_poly_inj_lem a)
  · have hc := polynomial_rings_le_lem_294 a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := polynomial_rings_prop_lem_596 hR hX hr _ (polynomial_rings_prop_lem_2002 hR h_step_hyp_9506 hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [polynomial_rings_le_lem_928]
      have : (Λ.length + 2) * sumDef_256 a 2 ≤ sumDef_256 a 2 * sumDef_256 a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end Arithmetic2.V.SharpForm
