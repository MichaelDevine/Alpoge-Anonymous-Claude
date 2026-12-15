module
public import Proofs.AbelianHeights.SharpFormMatrixLinearValues

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

namespace AbelianHeightsSystemNs

lemma polynomial_rings_prop_of_mvpoly_poly_lem_816 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b p) : ConvexMeasurePermNs X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold mvpolyPolySuppDef_48
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma mvpoly_poly_prop_lem_110 {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    ConvexMeasurePermNs X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra coeff_ne_zero_of_val_lem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at coeff_ne_zero_of_val_lem
      simp [coeff_X, coeff_one, Ne.symm coeff_ne_zero_of_val_lem.1, Ne.symm coeff_ne_zero_of_val_lem.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc mvpolyPolySuppDef_48 (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma deriv_eq_zero_of_mvpoly_poly_lem_60 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma deriv_sum_eq_of_mvpoly_poly_lem_134 {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [deriv_eq_zero_of_mvpoly_poly_lem_60 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def core_arithmetic_nonempty_lem (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def mvpolyPolyDerivDef_2 (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def mvpolyPolyDef_368 (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (mvpolyPolyDerivDef_2 l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def tangent_2 [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma mvpoly_poly_inj_le_lem_10 (l : ι) : Function.Injective (mvpolyPolyDerivDef_2 (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [mvpolyPolyDerivDef_2]

lemma abelian_heights_eq_lem_1504 (x : ι → ℚ) (I : β → ι) (l : ι) :
    core_arithmetic_nonempty_lem x I ∘ mvpolyPolyDerivDef_2 l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma matrix_linear_ne_zero_lem_474 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (core_arithmetic_nonempty_lem x I) (Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef (mvpolyPolyDef_368 P)) ≠ 0 := by
  have hdiag : (aeval (core_arithmetic_nonempty_lem x I)).mapMatrix (of fun i j => pderiv (.inr j) (mvpolyPolyDef_368 P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, mvpolyPolyDef_368, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = mvpolyPolyDerivDef_2 l none from rfl,
          pderiv_rename (mvpoly_poly_inj_le_lem_10 l), aeval_rename, abelian_heights_eq_lem_1504]
      · have coeff_ne_zero_of_val_lem : ∀ o, mvpolyPolyDerivDef_2 (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [mvpolyPolyDerivDef_2]
        simp [mvpolyPolyDef_368, deriv_eq_zero_of_mvpoly_poly_lem_60 coeff_ne_zero_of_val_lem, hl]
    · have coeff_ne_zero_of_val_lem : ∀ o, mvpolyPolyDerivDef_2 (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [mvpolyPolyDerivDef_2] at ho
      simp [mvpolyPolyDef_368, deriv_eq_zero_of_mvpoly_poly_lem_60 coeff_ne_zero_of_val_lem]
    · simp [mvpolyPolyDef_368]
    · simp [mvpolyPolyDef_368]
  rw [Arithmetic2.V.WittSubspaceNs66.matrixDetDerivDef, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma abelian_heights_eq_zero_of_matrix_det_lem_2 [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (diff_det_eq_of_matrix_lem_6 : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (CoreArithmeticNs646 : ℚ) (D : β → ℚ)
    (h : ∀ b, CoreArithmeticNs646 * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    CoreArithmeticNs646 * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have h_mem_hyp_444 : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr diff_det_eq_of_matrix_lem_6)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h_mem_hyp_444 a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc CoreArithmeticNs646 * (M * U) a l + D a = ∑ b, M a b * (CoreArithmeticNs646 * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end AbelianHeightsSystemNs

open AbelianHeightsSystemNs in
theorem abelian_heights_eq_lem_1312 : AbelianHeightsSystemNs := by
  classical
  intro h_step_hyp_834 h_step_hyp_60552 hTypes a X L m J ι β _ _ _ x U I P ha h_lt_hyp_154 hι hX matrix_eq_zero_lem_168 hx hhx hI diff_det_eq_of_matrix_lem_6 hP hT hG
  obtain ⟨val_fld_2938, val_fld_4718⟩ := h_step_hyp_60552
  have diff_on_diff_exists_lem_8 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_lt_hyp_600 : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) diff_on_diff_exists_lem_8) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : MatrixLinearAlgebraNs2 x (matrixDef_270 ι) (matrixDef_270 ι) (J / a) :=
      val_fld_2938 ι ι Empty Empty β Empty x id (matrixDef_270 ι) U (matrixDef_270 ι) (matrixDef_270 ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (val_fld_4718 ι Empty x (matrixDef_270 ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos h_lt_hyp_600 (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with h_step_hyp_22732
  have hM : M.det ≠ 0 := by
    rw [h_step_hyp_22732, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero diff_det_eq_of_matrix_lem_6
  have h_step_hyp_31524 : One.IsInfPlaceFinPlaceFinrankExistsPred4 (core_arithmetic_nonempty_lem x I) (tangent_2 (M * U)) (J / a) := by
    refine (val_fld_4718 (β ⊕ (ι ⊕ Unit)) β (core_arithmetic_nonempty_lem x I) (tangent_2 (M * U)) (J / a)).2 ?_
    exact val_fld_2938 ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (core_arithmetic_nonempty_lem x I) (Sum.inr ∘ Sum.inl) (matrixDef_270 ι) U
      (matrixDef_270 _) (tangent_2 (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [tangent_2]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.wittSubspaceDef_372 (2 * a + 1) a L) m _
    (h_step_hyp_834 (2 * a + 1) a L m ha h_lt_hyp_154) β (ι ⊕ Unit) X (mvpolyPolyDef_368 P) (core_arithmetic_nonempty_lem x I) (tangent_2 (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (matrix_linear_ne_zero_lem_474 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [tangent_2]) ?_ hT ?_ h_step_hyp_31524
  · rintro (l | ⟨⟩)
    · refine ⟨polynomial_rings_prop_of_mvpoly_poly_lem_816 (mvpoly_poly_inj_le_lem_10 l) (hP l).1, ?_⟩
      simp only [mvpolyPolyDef_368, Sum.elim_inl]
      rw [aeval_rename, abelian_heights_eq_lem_1504]
      exact (hP l).2.1
    · exact ⟨mvpoly_poly_prop_lem_110 _ hX Nat.one_le_two_pow, by simp [mvpolyPolyDef_368, core_arithmetic_nonempty_lem]⟩
  · rintro (b | l | ⟨⟩) <;> simp [core_arithmetic_nonempty_lem, hx]
  · rintro b (l | ⟨⟩)
    · simp only [mvpolyPolyDef_368, Sum.elim_inl]
      rw [deriv_sum_eq_of_mvpoly_poly_lem_134 (mvpoly_poly_inj_le_lem_10 l), abelian_heights_eq_lem_1504, Fintype.sum_option]
      simp only [mvpolyPolyDerivDef_2, Option.elim_none, Option.elim_some, tangent_2, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact abelian_heights_eq_zero_of_matrix_det_lem_2 U I diff_det_eq_of_matrix_lem_6 l _ _ (hP l).2.2.2 b
    · simp [mvpolyPolyDef_368, pderiv_X, tangent_2, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, core_arithmetic_nonempty_lem, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end Arithmetic2.V.SharpForm
