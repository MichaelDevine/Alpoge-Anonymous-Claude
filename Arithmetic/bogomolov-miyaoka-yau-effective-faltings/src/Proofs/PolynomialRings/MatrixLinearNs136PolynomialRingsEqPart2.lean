import Proofs.PolynomialRings.MatrixLinearNs136CoreArithmeticLe
import Proofs.PolynomialRings.MatrixLinearNs136SumEqMatrix
import Proofs.PolynomialRings.MatrixLinearNs136DerivEqMvpoly
import Proofs.PolynomialRings.MatrixLinearNs136PolynomialRingsMvpoly
import Proofs.PolynomialRings.MatrixLinearNs136ConvexMeasureLe
import Proofs.PolynomialRings.MatrixLinearNs136SumEq1676
import Proofs.ArtinGalois.ArtinGaloisValuesNs6ValuesPolynomialRingsEq
import Proofs.AbelianHeights.CoreArithmeticNs1714LogHeightLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136

open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.Variants.PolynomialRingsNs966
open Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.WittSubspacePointNs2 (mvpolyPolySuppDef_20 polynomial_rings_prop_of_mvpoly_poly_lem_890 poly_deriv_eq_of_coeff_lem matrix_linear_eq_zero_of_mvpoly_poly_lem_100 polynomial_rings_prop_of_mvpoly_poly_lem_240)
open Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.ArtinGaloisValuesNs6 (polynomial_rings_le_lem_1326 artin_galois_prop_lem_292 matrix_linear_prop_lem_2232 artin_galois_prop_lem_3028)
open Fintype (card)

theorem polynomial_rings_eq_lem_4970 : IsPolynomialRingsEqPred870 := by
  classical
  intro h_step_hyp_44440 h_step_hyp_7626 h_step_hyp_10822 G G' hL sz polynomial_rings_eq_lem_1228 h_ne_zero_hyp_1558 hLE h_eq_hyp_2550 h_step_hyp_8726 X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨hXs, -, g', hg', h_step_hyp_30148, h_eq_hyp_3552⟩ := id hX
  have matrix_eq_zero_lem_168 : (G' g' : ℝ) ≤ J := h_step_hyp_30148.1
  have coeff_ne_zero_of_val_lem : ¬ Exceptional (G' g) (X.z.val ∘ X.y) := fun h => h_eq_hyp_3552 (Or.inl h)
  have h_le_hyp_13234 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.IsMatrixLinearPropPred40 G g₀ J := fun k g₀ hk h1 h2 =>
    h_step_hyp_44440 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have val_fld_1682 : G g ≤ G^[1] g := hG.abelian_heights_le_lem_2 h0
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : G (G g) ≤ G^[2] g := hG.abelian_heights_le_lem_2 val_fld_1682
  have h_log_le_hyp_540 : G (G (G g)) ≤ G^[3] g := hG.abelian_heights_le_lem_2 polynomial_rings_mem_of_mvpoly_poly_lem_170
  have h_lt_hyp_74 : G (G (G (G g))) ≤ G^[4] g := hG.abelian_heights_le_lem_2 h_log_le_hyp_540
  have h_le_hyp_13138 : ∀ b, b ≤ G b := fun b => (hG.core_arithmetic_le_lem_36 b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have val_fld_2938 := h_le_hyp_13138 (G g)
  have val_fld_4718 := h_le_hyp_13138 (G (G g))
  obtain ⟨A, h_step_hyp_32108, h_step_hyp_44922, h_zmod_eq_hyp_14⟩ := h_step_hyp_7626 X g hXs
  set Y : ComplexAnalyticNs64 := A.artin_galois_eq_lem_7100
  have log_height_finrank_log_le_lem_8 : ∀ e f, AlgOfSize e Y.y f ↔ AlgOfSize e X.y f := fun e f => by
    simpa using (h_zmod_eq_hyp_14 X.K id e).2 f
  have h_step_hyp_54492 : ∀ e, Exceptional e (X.z.val ∘ Y.y) ↔ Exceptional e (X.z.val ∘ X.y) := fun e => (h_zmod_eq_hyp_14 ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := h_step_hyp_32108.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have h_le_hyp_12136 : ∀ e, 2 * g ≤ e → Y.PolynomialRingsNs10 e := fun e he => polynomial_rings_le_lem_1326 h_step_hyp_32108 he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => mvpolyPolySuppDef_20 (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have IsPolyCoeffNatDegLePred6 : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    poly_deriv_eq_of_coeff_lem (minpoly ℚ (x l)) (finrank ℚ F + 1) (IsPolyCoeffNatDegLePred6 l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, val_fld_1804, hD, hx', zmodDef_48, hgen⟩ := h_ne_zero_hyp_1558 Y (G g) ι F x f (h_le_hyp_12136 _ (by omega))
    (fun l => polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_890 _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have h_le_hyp_14634 : ∀ e, G g ≤ e → e ≤ G^[97] g → IsWittSubspaceMemPred14 e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      coeff_ne_zero_of_val_lem (CoreArithmeticNs1714.abelian_heights_prop_lem_178 ((h_step_hyp_54492 _).1 h) (hL.le (hG.abelian_heights_le_lem_2 h2) (by norm_num)))
  have h_eq_hyp_3784 : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    h_step_hyp_32108.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : ArtinGaloisNs758 := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, h_eq_hyp_3784⟩
  have h_step_hyp_21130 : IsWittSubspaceMemPred14 (G^[4] g) E₁.y z :=
    h_le_hyp_14634 _ (hG.up val_fld_1682 (by norm_num)) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have h_step_hyp_32710 : ∀ p e, e ≤ G^[4] g → AlgOfSize e E₁.y p → p ∈ z.A := fun p e he hp =>
    h_step_hyp_21130 p (artin_galois_prop_lem_3028 hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => h_step_hyp_32710 _ _ (hG.up polynomial_rings_mem_of_mvpoly_poly_lem_170 (by norm_num)) (hx' l).1
  have h_le_hyp_11190 : IsWittSubspaceMemPred14 (G^[7] g) X.y X.z :=
    ((polynomial_rings_eq_lem_1228 X (G^[7] g) J).1 (h_le_hyp_13234 7 _ (by norm_num) (hG.core_arithmetic_le_lem_262 7 g) le_rfl)).2.2.2
  have h_mem_hyp_4174 : ∀ p e, e ≤ G^[7] g → AlgOfSize e Y.y p → p ∈ X.z.A := fun p e he hp =>
    h_le_hyp_11190 p (artin_galois_prop_lem_3028 ((log_height_finrank_log_le_lem_8 e p).1 hp) he)
  have h_step_hyp_18748 : ∀ j, AlgOfSize (G g) Y.y (Y.w j) := fun j => artin_galois_prop_lem_3028 (h_step_hyp_32108.size.2.1 j) (by omega)
  have h_step_hyp_61984 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    h_mem_hyp_4174 _ _ (hG.up h_log_le_hyp_540 (by norm_num)) (artin_galois_prop_lem_292 sz hG (h_le_hyp_12136 _ (by omega)) b (h_step_hyp_18748 j))
  obtain ⟨Φ, N, val_fld_4070, h_abs_le_hyp_192, h_step_hyp_39190, h_step_hyp_7622, matrix_linear_eq_lem_5150⟩ := hLE Y (G (G g)) K₁ 𝒯 (h_le_hyp_12136 _ (by omega)) val_fld_1804
  have h_le_hyp_14164 : N ≤ G^[3] g := h_abs_le_hyp_192.trans h_log_le_hyp_540
  have h_card_le_hyp_402 : Φ.card ≤ G^[3] g := h_step_hyp_39190.1.trans h_log_le_hyp_540
  have h_step_hyp_11544 : ∀ φ : Φ, AlgOfSize (G^[3] g) X.y φ := fun φ =>
    artin_galois_prop_lem_3028 ((log_height_finrank_log_le_lem_8 _ _).1 (h_step_hyp_39190.2 φ φ.2)) h_log_le_hyp_540
  have h_step_hyp_29028 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    h_le_hyp_11190 φ (artin_galois_prop_lem_3028 (h_step_hyp_11544 φ) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
  have h_step_hyp_48286 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    h_mem_hyp_4174 _ _ (hG.core_arithmetic_le_lem_6198 4 h_log_le_hyp_540) (matrix_linear_prop_lem_2232 sz hG (h_le_hyp_12136 _ (by omega)) a (h_step_hyp_39190.2 φ φ.2))
  have h_le_hyp_4028 : X.SchemesCurvesNs180 (G^[3] g) (G (G^[3] g)) J :=
    CoreArithmeticNs1714.ComplexAnalyticNs64.abelian_heights_prop_lem_410 X h_step_hyp_44440 polynomial_rings_eq_lem_1228 hG (hG.core_arithmetic_le_lem_262 3 g) le_rfl
      (fun b _ => (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((polynomial_rings_eq_lem_1228 X (G^[3] g) J).2 h_le_hyp_4028 φ (h_step_hyp_11544 φ)).1 (h_step_hyp_7622 φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, diff_det_eq_of_matrix_lem_6, h_step_hyp_59630⟩ := h_eq_hyp_2550 X A E Φ (G^[3] g) J (h_le_hyp_13234 3 _ (by norm_num) (hG.core_arithmetic_le_lem_262 3 g) le_rfl)
    ⟨h_card_le_hyp_402, fun φ hφ => h_step_hyp_11544 ⟨φ, hφ⟩⟩ h_step_hyp_7622
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (zmodDef_48 _ (h_step_hyp_29028 φ)).2
  have matrix_linear_eq_lem_4296 : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.deriv_sum_eq_of_coeff_lem φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (zmodDef_48 _ (h_step_hyp_48286 φ a)).2
  have h_exp_hyp_80 : ∀ l, MatrixLinearNs1664.TensorLiouvilleTellNs.ArtinGaloisNs134 N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.deriv_sum_eq_of_coeff_lem φ a : ℚ) : F) := fun l => by
    have h := matrix_linear_eq_lem_5150 F z (h_le_hyp_14634 _ (val_fld_2938.trans val_fld_4718) (hG.up h_log_le_hyp_540 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, matrix_linear_eq_lem_4296] using h
  have h_step_hyp_47216 := h_step_hyp_10822 F ι Φ (Fin (X.m + X.s)) N E (mass_2 E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.deriv_sum_eq_of_coeff_lem φ) e
    val_fld_4070 hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd val_fld_4070 hq))))
    h_step_hyp_59630 h_exp_hyp_80
  haveI := 𝒯.core_arithmetic_prop_lem_1492
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have h_step_hyp_22128 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 h_step_hyp_44922
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have h_step_hyp_29732 : IsTranscendenceBasis ℚ E₁.y := h_step_hyp_22128.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have h_sum_hyp_218 : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [val_fld_1804.2] at h
      simpa [D', E₁, ComplexAnalyticNs64.y] using h
  have h_card_le_hyp_136 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨diff_on_diff_exists_lem_8, htan, h_mem_hyp_2074⟩ := h_step_hyp_8726 E₁ (G (G g)) ι F x' D' z h_step_hyp_29732 h_sum_hyp_218
    ⟨h_card_le_hyp_136, by omega, fun l => (hx' l).1⟩ (h_le_hyp_14634 _ (val_fld_2938.trans val_fld_4718) (hG.up h_log_le_hyp_540 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan h_mem_hyp_2074
  have h_step_hyp_11448 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → AlgOfSize (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have sumDef_588 : E₁.ConvexMeasureNs1988 (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨h_card_le_hyp_136.trans val_fld_4718, h_card_le_hyp_136.trans val_fld_4718, fun i => ?_⟩
      show AlgOfSize _ E₁.y (𝒯.D b (E₁.y i))
      have h := h_sum_hyp_218 (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact h_step_hyp_32710 _ _ h_lt_hyp_74 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) sumDef_588 (artin_galois_prop_lem_3028 (hx' l).1 val_fld_4718))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' artin_galois_exists_of_submodule_matrix_lem
    set absMeasurableDef : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = absMeasurableDef i := by
      rintro (j | u)
      · exact zmodDef_48 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have primeSpectrumIdealPrimeDef : ∀ i, AlgOfSize (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact PolynomialRingsNs130.artin_galois_eq_lem_8608 (algebraMap Y.K K₁) (artin_galois_prop_lem_3028 (h_step_hyp_18748 j) (h_le_hyp_13138 _))
      · exact (hx' l'').1
    have hP : AlgOfSize (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ primeSpectrumIdealPrimeDef
        ⟨f l, 1, polynomial_rings_prop_of_mvpoly_poly_lem_240 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_890 _ _), PolynomialRingsNs130.mvpoly_poly_eq_lem_34 _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have abs_sum_le_lem_246 := PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z t₁ absMeasurableDef ht₁ (f l)
    have witt_subspace_eq_zero_lem_174 : aeval t₁ (f l) = 0 :=
      matrix_linear_eq_zero_of_mvpoly_poly_lem_100 z abs_sum_le_lem_246.1 (h_step_hyp_32710 _ _ h_lt_hyp_74 hPi) (by
        rw [abs_sum_le_lem_246.2, (hfx l (x l'')).1, ← artin_galois_exists_of_submodule_matrix_lem]
        exact minpoly.aeval ℚ (x l''))
    have diff_deriv_eq_lem_12 := PolynomialRingsNs130.deriv_eq_of_mvpoly_poly_lem_214 (𝒯.D b) t₁ (f l)
    rw [witt_subspace_eq_zero_lem_174, map_zero] at diff_deriv_eq_lem_12
    have h_sum_le_hyp_20 : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact zmodDef_48 _ (h_step_hyp_61984 b j)
      · exact ⟨h_step_hyp_11448 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      PolynomialRingsNs130.sum_eq_lem_1676 z _ _ (fun i => (PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z t₁ absMeasurableDef ht₁ _).1) fun i => (h_sum_le_hyp_20 i).1
    rw [← diff_deriv_eq_lem_12, MatrixLinearNs768.TensorLiouvilleTellNs.WittSubspacePointNs2.artin_galois_eq_zero_lem_6] at h0
    simp only [fun i => (PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z t₁ absMeasurableDef ht₁ (pderiv i (f l))).2, fun i => (h_sum_le_hyp_20 i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have core_arithmetic_eq_lem_15176 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine PolynomialRingsNs130.polynomial_rings_prop_of_mvpoly_poly_lem_100 φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' artin_galois_exists_of_submodule_matrix_lem) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← artin_galois_exists_of_submodule_matrix_lem]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := diff_on_diff_exists_lem_8 (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have h_le_hyp_6196 : ConvexMeasurePermNs (mass_2 E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact h_step_hyp_47216
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [diff_det_eq_of_matrix_lem_6, val_fld_4070.ne']
  have h_le_hyp_4260 : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact h_card_le_hyp_402
  have log_height_abs_le_lem := PolynomialRingsNs130.combinatorics_graph_le_lem_8 hL hg' h_le_hyp_14164 h_le_hyp_4260
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast log_height_abs_le_lem
    push_cast at h
    linarith
  have h_card_lt_hyp := PolynomialRingsNs130.polynomial_rings_le_lem_522 (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.artin_galois_le_lem_3310 3 g; omega) (by positivity) hA
  have h_sum_hyp_258 : mass_2 E ≤ (N + 1) * N := PolynomialRingsNs130.convex_measure_le_lem_568 N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact PolynomialRingsNs130.sum_eq_lem_2436 _ fun b => PolynomialRingsNs130.polynomial_rings_prop_lem_1920 (htan (.inr b)) (by omega)
  · have h := PolynomialRingsNs130.sum_eq_of_matrix_det_lem_16 (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM h_mem_hyp_2074
      (by omega) (hL.le h_log_le_hyp_540 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact PolynomialRingsNs130.sum_eq_lem_1900 (fun a b => (N : ℚ) * e a b) core_arithmetic_eq_lem_15176
  · exact PolynomialRingsNs130.core_arithmetic_le_lem_6308 h_le_hyp_6196 (by linarith)

end Arithmetic2.MatrixLinearNs136
