import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolySupp

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift Bounded2 Tangent2)

namespace AbelianHeightsNs486
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218

theorem combinatorics_graph_le_lem_848 {G G' : ℕ → ℕ} (hT : FinrankLogStruct6) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * artinGaloisDef_10 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ artinGaloisDef_10 (G' g) F := by
  obtain ⟨-, hmono, ideal_mem_lem_130, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (witt_subspace_le_lem_534 hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have h_norm_le_hyp_32 : 4 ≤ y := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ h_norm_le_hyp_32
      _ ≤ G y := le_trans (by nlinarith) (witt_subspace_le_lem_1242 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := witt_subspace_le_lem_294 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : artinGaloisDef_10 (G (2 ^ g)) F ≤ artinGaloisDef_10 y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ artinGaloisDef_10 y F := (Nat.cast_le.2 h2).trans (ideal_mem_lem_130 y)
  have hC : ((4 : ℕ) : ℝ) * artinGaloisDef_10 y F ≤ artinGaloisDef_10 (4 * y) F := hmul y 4
  have hD : artinGaloisDef_10 (4 * y) F ≤ artinGaloisDef_10 (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end AbelianHeightsNs486

open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.WittSubspaceNs218 AbelianHeightsNs486 in
theorem witt_subspace_eq_lem_1542 : AbelianHeightsNs486 := by
  intro hT G G' hL h_eq_hyp_862 h_step_hyp_13586 g n N Φ hN hhom supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_33510 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_step_hyp_33510 (fun _ => 1) (by simp)) none)
  have h_ne_zero_hyp_1574 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans supp_coeff_le_of_mvpoly_poly_lem_80.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have diff_deriv_eq_lem_12 : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_step_hyp_47216 : WittSubspaceNs424.ConvexMeasurePermNs β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homog_iff_of_mvpoly_poly_lem β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (supp_coeff_le_of_mvpoly_poly_lem_80.1.trans hg2.le),
      fun α => (coeff_le_of_mvpoly_poly_lem_60 _ α).trans ((abelian_heights_le_of_mvpoly_poly_lem_26 e Φ).trans supp_coeff_le_of_mvpoly_poly_lem_80.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have witt_subspace_eq_zero_lem_174 : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (diff_deriv_eq_lem_12 none).trans_ne hx0
  have hv1 : ∀ s t, matrixDef_10 w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have matrix_linear_eq_lem_4296 : ∀ s (i : Unit), ∑ l, matrixDef_10 w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [matrixDef_10, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [diff_deriv_eq_lem_12, diff_deriv_eq_lem_12, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_step_hyp_13586 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_step_hyp_47216) F x' (matrixDef_10 w)
    ⟨witt_subspace_eq_zero_lem_174, diff_det_eq_of_matrix_lem_6, hv1, matrix_linear_eq_lem_4296⟩ with ⟨H, h_ne_zero_hyp_280, ⟨⟨k, hk⟩, IsPolyCoeffNatDegLePred6, hcoeff⟩, h_step_hyp_45232⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := witt_subspace_le_lem_1326 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_ne_zero_hyp_280, (weighted_homog_iff_of_mvpoly_poly_lem _ H k).1 hk,
      ⟨IsPolyCoeffNatDegLePred6.trans (h1.trans (hL.2 g)), ?_⟩, h_step_hyp_45232⟩
    calc mvpolyPolySuppDef_64 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := abelian_heights_prop_of_mvpoly_poly_lem_2 H IsPolyCoeffNatDegLePred6 hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨matrixDef_68 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => matrixDef_10 w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => matrixDef_10 w s (matrixDef_68 j t)).det
        rw [diff_deriv_eq_lem_12, matrix_det_eq_lem_138]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => matrixDef_10 w s (.inl t)).det
        rw [map_neg, diff_deriv_eq_lem_12, matrix_det_eq_lem_128, ← hc, mul_one]
    have h_eq_hyp_3116 : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded2 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, deriv_prop_of_mvpoly_poly_lem_30 _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 e supp_coeff_le_of_mvpoly_poly_lem_80)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, mvpoly_poly_tot_deg_eq_lem_20 (deriv_prop_of_mvpoly_poly_lem_30 _ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 e supp_coeff_le_of_mvpoly_poly_lem_80))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_step_hyp_33510 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_step_hyp_44314 := h_eq_hyp_862 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f h_eq_hyp_3116 hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_step_hyp_44314
    have h_eq_zero_hyp_102 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => matrixDef_10 w s (I.1 t)).det
    have h_step_hyp_9594 : ∀ b, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_step_hyp_44948 : ∑ s : Fin n, WittSubspaceNs424.logHeightDef β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_step_hyp_9594 _
        _ = n * logHeight x' := by simp
    have h_eq_hyp_1790 : ∑ b : Unit, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' := by simpa using h_step_hyp_9594 ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_step_hyp_51730 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, WittSubspaceNs424.logHeightDef β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_eq_hyp_1790 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_le_hyp_12796 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have h_eq_hyp_1326 : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * artinGaloisDef_10 (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := h_eq_hyp_1326
      _ ≤ finrank ℚ F * artinGaloisDef_10 (G' g) F := mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_848 hT hL g F) hd

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
