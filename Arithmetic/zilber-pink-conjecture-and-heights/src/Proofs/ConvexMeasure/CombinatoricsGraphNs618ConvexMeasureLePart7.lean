module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart25
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart56
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

def IsConvexMeasureLePred90 (𝔟 : MatrixLinearNs1896 A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.IsPolynomialRingsExistsPred102 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1)))
    ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ (A.pl P).T.tensorPower E (A.IsPolynomialRingsExistsPred102 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1))))).toReal

theorem convex_measure_le_lem_4030 (𝔟 : MatrixLinearNs1896 A.M) (s : ℤ) (E : ℝ) : 0 ≤ IsConvexMeasureLePred90 P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem convex_measure_le_lem_626 (𝔟 : MatrixLinearNs1896 A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : IsConvexMeasureLePred90 P 𝔟 s E ≤ E * 𝔟.artinGaloisDef_56 := by
  set T := (A.pl P).T
  set I := A.IsPolynomialRingsExistsPred102 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.prop_fld_224 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1))
  have hrk : T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by rw [hpure.2, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 𝔟 hp]
  have h_le_hyp_860 : T.rel I (T.tensorPower E I) = ENNReal.ofReal (E * 𝔟.artinGaloisDef_56) := by
    have h := WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.convex_measure_eq_zero_lem_766 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ T.tensorPower E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.IsPolynomialRingsExistsPred102 P (𝔟.b 0)).map (WittSubspaceNs806.ev s 0) ⊔ T.tensorPower E I) ≤ T.rel I (T.tensorPower E I) :=
    MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.artinGaloisDef_56 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.tensorPower E I)).toReal := ENNReal.toReal_mono (by rw [h_le_hyp_860]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.artinGaloisDef_56 := by rw [h_le_hyp_860, ENNReal.toReal_ofReal hnn]

theorem convex_measure_eq_zero_lem_770 (s : ℤ) (E : ℝ) : IsConvexMeasureLePred90 P (MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (convex_measure_le_lem_4030 P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.IsPolynomialRingsExistsPred102 P ((MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)).convex_measure_eq_lem_120 ((s : ℚ), 1)))
        ((A.IsPolynomialRingsExistsPred102 P ((MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)).b e)).map (WittSubspaceNs806.ev s e) ⊔
          (A.pl P).T.tensorPower E (A.IsPolynomialRingsExistsPred102 P ((MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)).convex_measure_eq_lem_120 ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := WittSubspaceNs806.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, WittSubspaceNs806.witt_subspace_eq_lem_2214]
  have matrix_linear_mem_lem_1702 : matrixMatrixDef_262 ℚ t * matrixMatrixDef_262 ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, WittSubspaceNs806.witt_subspace_eq_lem_2214, matrixMatrixDef_262]
  have h_step_hyp_6472 : (⊤ : A.M.Sub Unit) ≤ MatrixLinearNs110.IsAbsExistsPred156 t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ t * matrixMatrixDef_262 ℚ r) ⊤ := by rw [matrix_linear_mem_lem_1702, CoreArithmeticNs170.Sub.matrix_eq_lem]
      _ = CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ t) (CoreArithmeticNs170.Sub.map (matrixMatrixDef_262 ℚ r) ⊤) := by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      _ ≤ MatrixLinearNs110.IsAbsExistsPred156 t ⊤ := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_top
  have hsplit := MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_20 (A := A) (ℓ := P) log_height_finrank_eq_zero_of_mvpoly_poly_lem (⊤ : A.M.Sub (Fin 1))
  rw [MatrixLinearNs1896.convex_measure_eq_lem_1444, MatrixLinearNs1896.convex_measure_eq_lem_7372, ← hsplit]
  have hle : A.IsPolynomialRingsExistsPred102 P (⊤ : A.M.Sub Unit) ≤ A.IsPolynomialRingsExistsPred102 P (MatrixLinearNs110.IsAbsExistsPred156 t ⊤) := (A.IsPolynomialRingsExistsPred102 P).monotone h_step_hyp_6472
  rw [(A.pl P).T.convex_measure_eq_zero_lem_766 (le_sup_of_le_left hle)]
  simp

theorem convex_measure_eq_zero_lem_34 (s : ℤ) (E : ℝ) : IsConvexMeasureLePred90 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold IsConvexMeasureLePred90
  simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444, MatrixLinearNs110.matrix_eq_lem_1346]
  simp [(A.pl P).T.convex_measure_eq_zero_lem_766 bot_le]

theorem convex_measure_finite_lem_10 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem padic_val_le_lem_30 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) {s u : ℤ} (artin_galois_eq_lem_9628 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - IsConvexMeasureLePred90 P 𝔟 s (2 * R)) ≤
      A.primePrimeDef_26 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((A.pl P).nu_2 ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set artinGaloisDef_94 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with matrix_linear_lt_lem_254
  have h_step_hyp_39262 : s - u ≠ 0 := sub_ne_zero.2 artin_galois_eq_lem_9628
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_step_hyp_39262) hd
  set I := A.IsPolynomialRingsExistsPred102 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.prop_fld_224 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1))
  have hrk : T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by rw [hpure.2, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 𝔟 hp]
  have h_eq_hyp_1614 : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (convexMeasureDef_306 u).det ≠ 0 := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  set h_step_hyp_52500 : A.M.Sub (Fin n) := 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (convexMeasureDef_306 u) n with h_step_hyp_43610
  have hN : MatrixLinearNs110.IsAbsExistsPred156 (WittSubspaceNs806.shift n) h_step_hyp_52500 ≤ h_step_hyp_52500 := by
    rw [MatrixLinearNs110.IsAbsExistsPred156, WittSubspaceNs806.witt_subspace_eq_lem_1184]
    exact MatrixLinearNs1896.matrix_le_lem_232 𝔟 hg Polynomial.X n
  have h_step_hyp_31016 : ConvexMeasureNs826.matrixLinearDef_900 h_step_hyp_52500 = n * 𝔟.artinGaloisDef_56 := MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 hg n
  have hfin : (Set.range z.step).Finite := convex_measure_finite_lem_10 hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((artinGaloisDef_94 : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [matrix_linear_lt_lem_254]
  have hnq : ∀ i : ℕ, T.tensorPower ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.IsPolynomialRingsExistsPred102 P (U i)) ≤
      T.tensorPower ((R : ℝ) * (artinGaloisDef_94 : ℝ)) ((A.pl P).val_fld_6074 (artinGaloisDef_94 • z)).pt.1 := by
    intro i
    have h' := WittSubspaceNs806.witt_subspace_le_lem_42 (A.pl P) hfin artinGaloisDef_94 (R : ℝ) (i : ℝ)
    rw [A.prop_fld_2220, ← hqr]
    exact h'
  set N := T.tensorPower ((R : ℝ) * (artinGaloisDef_94 : ℝ)) ((A.pl P).val_fld_6074 (artinGaloisDef_94 • z)).pt.1 with h_step_hyp_57466
  set Y := T.tensorPower ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with h_step_hyp_54166
  have h_eq_zero_hyp_34 : Y ≤ N := by
    have h' := hnq n
    rwa [top, MatrixLinearNs110.core_arithmetic_eq_lem_14748] at h'
  have core_arithmetic_eq_lem_23628 := WittSubspaceNs806.padic_val_prop_lem P h_step_hyp_39262 mono top hnq hN
  set abelianHeightsDef_156 := CoreArithmeticNs170.Sub.map (WittSubspaceNs806.ev (s - u) n) (A.IsPolynomialRingsExistsPred102 P h_step_hyp_52500) with h_step_hyp_25070
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ T.tensorPower (2 * R) I) + T.rel abelianHeightsDef_156 N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := ConvexMeasureNs2026.matrixDef_736 !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := MatrixLinearNs110.IsAbsExistsPred156 F' (𝔟.b e) with hG'
    have h_step_hyp_62446 : matrixMatrixDef_262 ℚ F' = ConvexMeasureNs2026.matrixDef_736 !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_174]
      rfl
    have mvpoly_poly_tot_deg_le_lem_206 : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * convexMeasureDef_306 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [convexMeasureDef_306]
    have h_step_hyp_16948 : CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (convexMeasureDef_306 u) e) G' = 𝔟.b e := by
      rw [hG', MatrixLinearNs110.IsAbsExistsPred156, h_step_hyp_62446, CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_104, mvpoly_poly_tot_deg_le_lem_206, ConvexMeasureNs2026.matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]
    have matrix_eq_zero_lem_168 : MatrixLinearNs110.IsAbsExistsPred156 (ConvexMeasureNs2026.trunc ℤ n e) G' ≤ h_step_hyp_52500 := by
      have h_le_hyp_14222 : G' ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_736 (convexMeasureDef_306 u) e) (𝔟.b e) := by
        rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, h_step_hyp_16948]
      rw [MatrixLinearNs110.IsAbsExistsPred156, WittSubspaceNs806.padic_val_ne_zero_lem_8]
      exact le_trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h_le_hyp_14222) (le_iSup (fun e' =>
        CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.trunc ℚ n e') (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_736 (convexMeasureDef_306 u) e') (𝔟.b e'))) e)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : WittSubspaceNs806.ev (s - u) e * F' = WittSubspaceNs806.ev s e := by
      rw [hF']
      erw [ConvexMeasureNs2026.polynomial_rings_eq_of_matrix_lem_176]
      congr 1
      simp
    have h2 : CoreArithmeticNs170.Sub.map (WittSubspaceNs806.ev s e) (A.IsPolynomialRingsExistsPred102 P (𝔟.b e)) ≤ CoreArithmeticNs170.Sub.map (WittSubspaceNs806.ev (s - u) e) (A.IsPolynomialRingsExistsPred102 P G') := by
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (A.convex_measure_eq_of_matrix_lem_88 P F' (𝔟.b e))
    have h3 := WittSubspaceNs806.padic_val_le_lem_6 P h_step_hyp_39262 matrix_eq_zero_lem_168
    set h_eq_hyp_5836 := CoreArithmeticNs170.Sub.map (WittSubspaceNs806.ev s e) (A.IsPolynomialRingsExistsPred102 P (𝔟.b e)) with h_diff_on_diff_hyp_14
    have h_mem_hyp_1762 : h_eq_hyp_5836 ∈ T.C Unit := T.matrix_mem_fld_2 _ _ (A.prop_fld_224 P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (h_eq_hyp_5836 ⊔ T.tensorPower ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (h_eq_hyp_5836 ⊔ T.tensorPower ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    have h_step_hyp_45530 : T.tensorPower ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ h_eq_zero_hyp_34
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [h_step_hyp_54166, e1]
      exact (T.submodule_abs_le_lem_32 _ hpure.1.1 T.convex_measure_le_lem_3976).2 h_eq_hyp_1614
    have t2 : T.rel (h_eq_hyp_5836 ⊔ T.tensorPower ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel abelianHeightsDef_156 N := by
      calc _ ≤ T.rel h_eq_hyp_5836 N + T.rel (T.tensorPower ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MatrixLinearNs938.core_arithmetic_le_lem_1324 _ h_eq_hyp_5836 N _ N
        _ = T.rel h_eq_hyp_5836 N := by rw [T.convex_measure_eq_zero_lem_766 h_step_hyp_45530, add_zero]
        _ ≤ T.rel (abelianHeightsDef_156 ⊔ Y) N := MatrixLinearNs938.convex_measure_le_lem_2076 _ (h2.trans h3) N
        _ ≤ T.rel abelianHeightsDef_156 N + T.rel Y N := by simpa using MatrixLinearNs938.core_arithmetic_le_lem_1324 _ abelianHeightsDef_156 N Y N
        _ = T.rel abelianHeightsDef_156 N := by rw [T.convex_measure_eq_zero_lem_766 h_eq_zero_hyp_34, add_zero]
    have matrix_linear_le_lem_2088 := WittSubspaceNs806.witt_subspace_le_lem_8 (T := T) hpure.1.1 h_mem_hyp_1762 (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add matrix_linear_le_lem_2088 t2
      _ = _ := rfl
  have h_le_hyp_6704 : 0 ≤ 𝔟.artinGaloisDef_56 := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_lt_hyp_888 : 0 < w := by rw [hw]; exact_mod_cast hw1
  set h_eq_hyp_2464 := ConvexMeasureNs826.matrixLinearDef_900 (h_step_hyp_52500 ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun j : Fin n => U j) with h_step_hyp_28068
  have h_step_hyp_38460 : T.rel abelianHeightsDef_156 N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add core_arithmetic_eq_lem_23628)
  have h_step_hyp_62182 : (T.rel abelianHeightsDef_156 N).toReal ≤ w * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top core_arithmetic_eq_lem_23628
    rw [ENNReal.toReal_add h_step_hyp_38460 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [h_step_hyp_31016, hn'] at e2
    have h1 := le_max_left (w * h_eq_hyp_2464) 0
    have h2 : max (w * (2 * R * 𝔟.artinGaloisDef_56)) 0 = w * (2 * R * 𝔟.artinGaloisDef_56) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have h_abs_hyp_36 : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464)) / w ≤
      (T.rel I ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ T.tensorPower (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ T.tensorPower (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right)
      have h' := WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.convex_measure_eq_zero_lem_766 bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.IsPolynomialRingsExistsPred102 P (𝔟.b e)).map (WittSubspaceNs806.ev s e) ⊔ T.tensorPower (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, h_step_hyp_38460⟩) (key e)
    rw [ENNReal.toReal_add hm h_step_hyp_38460, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ h_lt_hyp_888, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464)) / w ≤ IsConvexMeasureLePred90 P 𝔟 s (2 * R) :=
    le_ciInf h_abs_hyp_36
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) + w * IsConvexMeasureLePred90 P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ h_lt_hyp_888] at hτ
    linarith [mul_comm (IsConvexMeasureLePred90 P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * (artinGaloisDef_94 : ℝ) * T.artinGaloisDef_56 I - (T.rel I N).toReal ≤
      T.convexMeasureDef_562 I ((A.pl P).nu_2 (artinGaloisDef_94 • z)).pt.1 := WittSubspaceNs806.witt_subspace_le_lem_68 (A.pl P) hpure.1 z artinGaloisDef_94 (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.matrixDef_630 (convexMeasureDef_306 u) z R = h_eq_hyp_2464 - R * 𝔟.artinGaloisDef_56 := rfl
  show w * (𝔟.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - IsConvexMeasureLePred90 P 𝔟 s (2 * R)) ≤
    T.convexMeasureDef_562 I ((A.pl P).nu_2 (artinGaloisDef_94 • z)).pt.1
  rw [hcon]
  calc w * (h_eq_hyp_2464 - R * 𝔟.artinGaloisDef_56 - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - IsConvexMeasureLePred90 P 𝔟 s (2 * R))
      = ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * w * 𝔟.artinGaloisDef_56 -
          (w * (2 * R * 𝔟.artinGaloisDef_56 - h_eq_hyp_2464) + w * IsConvexMeasureLePred90 P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.integrable_integral_eq_of_tendsto_lem) * w * 𝔟.artinGaloisDef_56 - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem integrable_eq_lem_138 (c : CoreArithmeticNs2430 A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => IsConvexMeasureLePred90 P (c.step a) s E := by
  have h := ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => IsConvexMeasureLePred90 P 𝔟 s E) (convex_measure_eq_zero_lem_34 P s E)
    (convex_measure_eq_zero_lem_770 P s E)
  simpa using h

theorem integral_le_lem_50 (c : CoreArithmeticNs2430 A.M) {s u : ℤ} (artin_galois_eq_lem_9628 : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) :
    c.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * (c.convex_measure_eq_lem_120 ((s : ℚ), 1)).integrable_integral_eq_of_tendsto_lem - ∫ a, IsConvexMeasureLePred90 P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((A.pl P).nu_2 z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with h_step_hyp_13888
  have hp : p ≠ 0 := by simp [h_step_hyp_13888, Prod.ext_iff]
  have h_step_hyp_39262 : s - u ≠ 0 := sub_ne_zero.2 artin_galois_eq_lem_9628
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 h_step_hyp_39262) hd
  set artinGaloisDef_94 : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with matrix_linear_lt_lem_254
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have h_lt_hyp_888 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((artinGaloisDef_94 : ℝ≥0) : ℝ) = w := by simp [matrix_linear_lt_lem_254, hw]
  have hm : mass_2 (A.M.Sub Unit) = 1 := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_2252 A
  set y := c.convex_measure_eq_lem_120 p with hy
  have core_arithmetic_exists_lem_630 : ∀ a, y.step a = (c.step a).convex_measure_eq_lem_120 p := fun a => ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  have h_eq_hyp_1468 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : MatrixLinearNs1896 A.M => 𝔟.convex_measure_eq_lem_120 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (core_arithmetic_exists_lem_630 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).nu_2 (artinGaloisDef_94 • z) with core_arithmetic_le_lem_1142
  have h_eq_zero_hyp_154 : (A.pl P).convex_measure_eq_lem_7024 n0 = 0 := ((A.pl P).abs_eq_zero_lem_218 (artinGaloisDef_94 • z) 0).2.1
  have hg : (convexMeasureDef_306 u).det ≠ 0 := by simp [convexMeasureDef_306, Matrix.det_fin_two]
  set f : MatrixLinearNs1896 A.M → ℝ := fun 𝔟 =>
    𝔟.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * 𝔟.artinGaloisDef_56 - IsConvexMeasureLePred90 P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixDef_630 (convexMeasureDef_306 u) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0 :=
    ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => 𝔟.matrixDef_630 (convexMeasureDef_306 u) z R)
      (by simp only [ConvexMeasureNs2026.ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
      (by simp only [ConvexMeasureNs2026.ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_lem_2104])
  have hI2 := FilteredRingGrading.integrable_integral_lt_lem y
  have has_deriv_eq_lem_70 := integrable_eq_lem_138 P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixDef_630 (convexMeasureDef_306 u) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) -
        z.integrable_integral_eq_of_tendsto_lem * (ConvexMeasureNs2062.val (y.step a) - if a < 0 then mass_2 (A.M.Sub Unit) else 0) -
          IsConvexMeasureLePred90 P (c.step a) s (2 * R) := by
    funext a
    rw [core_arithmetic_exists_lem_630 a, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have matrix_eq_zero_lem_168 : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixDef_630 (convexMeasureDef_306 u) z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) -
        z.integrable_integral_eq_of_tendsto_lem * (ConvexMeasureNs2062.val (y.step a) - if a < 0 then mass_2 (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have h_integral_hyp_20 : ∫ a, f (c.step a) =
      c.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem - ∫ a, IsConvexMeasureLePred90 P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub matrix_eq_zero_lem_168 has_deriv_eq_lem_70,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← FilteredRingGrading.integral_le_lem_112]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact matrix_eq_zero_lem_168.sub has_deriv_eq_lem_70
  have hgint : MeasureTheory.Integrable fun a => A.primePrimeDef_26 P ((c.step a).convex_measure_eq_lem_120 p) n0 := by
    have h' := ConvexMeasureNs2026.ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 => A.primePrimeDef_26 P (𝔟.convex_measure_eq_lem_120 p) n0)
      (by simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444]; exact MatrixLinearNs110.prime_eq_zero_lem_42 P n0)
      (by simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444]; exact MatrixLinearNs110.witt_subspace_eq_zero_of_prime_lem P h_eq_zero_hyp_154)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have matrix_linear_exists_lem_288 : ∀ a, w * f (c.step a) ≤ A.primePrimeDef_26 P ((c.step a).convex_measure_eq_lem_120 p) n0 :=
    fun a => padic_val_le_lem_30 P (c.deg a) artin_galois_eq_lem_9628 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.primePrimeDef_26 P ((c.step a).convex_measure_eq_lem_120 p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint matrix_linear_exists_lem_288
  rw [MeasureTheory.integral_const_mul, h_integral_hyp_20] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.primePrimeDef_26 P ((c.step a).convex_measure_eq_lem_120 p) n0 := by
    rw [MatrixLinearNs110.integral_eq_of_prime_lem_2 P h_eq_hyp_1468 h_eq_zero_hyp_154]
    simp_rw [core_arithmetic_exists_lem_630]
  rw [← hby] at hmono
  have h_step_hyp_28482 : ∀ n, (A.pl P).b y n = (A.pl P).b y.matrix_linear_eq_lem_3254 n := fun n => by
    have h' := (A.pl P).convex_measure_eq_lem_1024 1 (-y.integrable_integral_eq_of_tendsto_lem) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have h_eq_hyp_2426 : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).nu_2 (t • x) = (A.pl P).nu_2 (t • x.matrix_linear_eq_lem_3254) := by
    intro x t
    show (A.pl P).val_fld_6074 (t • x).matrix_linear_eq_lem_3254 = (A.pl P).val_fld_6074 (t • x.matrix_linear_eq_lem_3254).matrix_linear_eq_lem_3254
    rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.convex_measure_eq_zero_lem_670 hm]
  have hy0 : y.matrix_linear_eq_lem_3254.integrable_integral_eq_of_tendsto_lem = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_532 hm y
  have hx0 : (artinGaloisDef_94 • z.matrix_linear_eq_lem_3254).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, mul_zero]
  have polynomial_rings_eq_lem_774 : (1 : ℝ≥0) ≤ artinGaloisDef_94 := by rw [matrix_linear_lt_lem_254]; exact_mod_cast hw1
  have h_lt_hyp_1826 : artinGaloisDef_94⁻¹ ≤ 1 := inv_le_one_of_one_le₀ polynomial_rings_eq_lem_774
  have mvpoly_poly_supp_mem_lem_114 := core_arithmetic_le_lem_1952 (A.pl P) hy0 hx0 h_lt_hyp_1826
  have polynomial_rings_eq_lem_1442 : artinGaloisDef_94 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos polynomial_rings_eq_lem_774)
  have h_step_hyp_62604 : artinGaloisDef_94⁻¹ • artinGaloisDef_94 • z.matrix_linear_eq_lem_3254 = z.matrix_linear_eq_lem_3254 := by rw [smul_smul, inv_mul_cancel₀ polynomial_rings_eq_lem_1442, one_smul]
  rw [h_step_hyp_62604] at mvpoly_poly_supp_mem_lem_114
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.matrix_linear_eq_lem_3254 ((A.pl P).nu_2 (artinGaloisDef_94 • z.matrix_linear_eq_lem_3254)) := by
    rw [h_step_hyp_28482, core_arithmetic_le_lem_1142, h_eq_hyp_2426]
  have e2 : (A.pl P).b y ((A.pl P).nu_2 z) = (A.pl P).b y.matrix_linear_eq_lem_3254 ((A.pl P).nu_2 z.matrix_linear_eq_lem_3254) := by
    rw [h_step_hyp_28482]
    have h' := h_eq_hyp_2426 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have h_eq_hyp_2358 : ((artinGaloisDef_94⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [h_eq_hyp_2358, ← e1] at mvpoly_poly_supp_mem_lem_114
  calc _ = 1 / w * (w * (c.matrixDef_630 (convexMeasureDef_306 u) z R - z.integrable_integral_eq_of_tendsto_lem * y.integrable_integral_eq_of_tendsto_lem -
          ∫ a, IsConvexMeasureLePred90 P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := mvpoly_poly_supp_mem_lem_114

end AnalyticZeroFree
