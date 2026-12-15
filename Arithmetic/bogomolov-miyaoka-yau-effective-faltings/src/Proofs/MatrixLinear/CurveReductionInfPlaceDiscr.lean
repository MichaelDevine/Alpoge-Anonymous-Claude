module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart9
public import Proofs.ArtinGalois.CurveReductionAbsEq1458
public import Proofs.ArtinGalois.CurveReductionArtinGaloisInf
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart3
public import Proofs.MatrixLinear.CurveReductionMatrixLinearInf
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
import all Proofs.MatrixLinear.CurveReductionMatrixLinearInf

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (h : C.ArtinGaloisNs30 J b)
include hG hs h

theorem ArtinGaloisNs30.inf_place_discr_finrank_exists_lem (hT : CoreArithmeticStruct80) (hd : d ≤ b) (he : X.CoreArithmeticNs10 J e) (matrix_eq_zero_lem_168 : X.size ≤ J)
    (k : CoreArithmeticNs88 s.σ.g) :
    ∃ (f : Fin (coreArithmeticDef_1262 s.σ.g k.1) → X.K) (lam : Fin (coreArithmeticDef_1262 s.σ.g k.1) → ℝ),
      ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1) ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1)
        ((jump^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ jump^[5] G b) f lam ∧
      ∀ a, X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) k.1 (jump^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (jump^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := jump^[4] G with h_step_hyp_47006
  have hH : CoreArithmeticNs3170 H := hG.abs_le_lem_2052 4
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ jump^[5] G b := fun n hn hx =>
    hG.core_arithmetic_le_lem_1664 (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 hn hx) (by norm_num)
  have h_iff_hyp_86 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.core_arithmetic_le_lem_2330 hij le_rfl
  have h_le_hyp_1782 : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.core_arithmetic_le_lem_2330 (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.genus
  have hgb : s.σ.g ≤ G^[5] b := hG.core_arithmetic_le_lem_78 5 hs.model.genus
  have hdb : d ≤ G^[5] b := hG.core_arithmetic_le_lem_78 5 hd
  have hcb : wittSubspaceDef_332 s.σ.g ≤ G^[5] b := core_arithmetic_le_lem_6068 hG (i := 0) hg0
  have abs_eq_lem_1206 : k.1 ≤ G^[5] b := exp_le_lem_82 hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, h_mem_hyp_2074⟩ : ∃ u : Fin (coreArithmeticDef_1262 s.σ.g k.1) → X.K,
      (∀ a, X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.SchemesCurvesStruct118 k.1 :=
    SchemesCurvesNs262.PolynomialRingsNs2092.lin_indep_submodule_eq_lem hG hg hgb hdb hcb he (C.schemes_curves_mem_lem_198 (s.σ.base 0)) (C.schemes_curves_mem_lem_198 (s.σ.base 1))
      C.covers (by omega) abs_eq_lem_1206
  have hs0 : s.CoreArithmeticNs3446 (G^[0] b) := hs
  have hm : coreArithmeticDef_1262 s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (core_arithmetic_le_lem_6530 hG hgb abs_eq_lem_1206)
  have hΦ : Nat.card s.CoreArithmeticStruct60 ≤ H b := hGH 4 (by norm_num) (hs0.card_le_lem_1110 hG)
  have hB : s.logSumDef_4 ≤ H b := hGH 20 (by norm_num) (hs0.card_le_lem_1214 hG)
  have hn : s.σ.coreArithmeticDef_362 * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.tensor_liouville_le_lem_8 (hs.model.core_arithmetic_le_lem_2126 hG (i := 0)) (hG.core_arithmetic_le_lem_78 3 hs.branch.degree))
  have h_le_hyp_1824 : k.1 ≤ H b := hGH 5 (by norm_num) abs_eq_lem_1206
  have h_mem_hyp_2858 : b ≤ H b := hH.core_arithmetic_le_lem_262 1 b
  have h_le_hyp_7018 : s.σ.coreArithmeticDef_362 * s.β.d * (k.1 * s.wittSubspaceDef_754) ≤ s.logSumDef_4 := by
    have hk' : k.1 ≤ 8 * s.σ.coreArithmeticDef_362 + 2 := by
      unfold WittSubspaceNs8.coreArithmeticDef_362
      omega
    have hF : 0 < Fintype.card (CoreArithmeticStruct444 s.σ.g) := Fintype.card_pos
    unfold ArtinGaloisNs502.logSumDef_4 ArtinGaloisNs502.coreArithmeticDef_822
    calc s.σ.coreArithmeticDef_362 * s.β.d * (k.1 * s.wittSubspaceDef_754)
        ≤ (s.σ.coreArithmeticDef_362 * s.β.d + 1) * ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (CoreArithmeticStruct444 s.σ.g) * (s.σ.coreArithmeticDef_362 * s.β.d + 1) *
          ((8 * s.σ.coreArithmeticDef_362 + 2) * s.wittSubspaceDef_754) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.artin_galois_le_lem_2236
    simp only [Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.ArtinGaloisNs30 J (H^[2] b) := h.mono (h_mem_hyp_2858.trans (h_le_hyp_1782 (by norm_num)))
  have hu1 : ∀ a, X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have matrixLinearDef_1304 : ∀ (η : s.CoreArithmeticStruct60) a,
      C.IsArtinGaloisEqPred1774 J (s.coreArithmeticDef_2152 η) (H^[2] b) (((C.mvpolyPolyDef_368 hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono h_mem_hyp_2858).triv hG (hs.mono h_mem_hyp_2858) (s.coreArithmeticDef_2152 η) η h_le_hyp_1824 (hu1 a)).mono
      (hG.core_arithmetic_le_lem_6656 (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have h_step_hyp_8424 : ∀ h_step_hyp_31022 : s.CoreArithmeticStruct60, Nat.card (Fin (coreArithmeticDef_1262 s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (h_le_hyp_1782 (by norm_num))
  have matrix_linear_mem_lem_1702 : ∀ η (γ : Fin (coreArithmeticDef_1262 s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.coreArithmeticDef_362 * s.β.d →
      (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (((C.mvpolyPolyDef_368 hT).frame η).artinGaloisDef_116
        (∏ a, ((C.mvpolyPolyDef_368 hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.prod_le_of_card_lem hG η (κ := Fin (coreArithmeticDef_1262 s.σ.g k.1)) (h_step_hyp_8424 η)
      (matrixLinearDef_1304 η) (fun a => ((C.witt_subspace_prop_lem_730 hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (h_le_hyp_1782 (by norm_num)))).trans
      (hG.core_arithmetic_le_lem_6656 (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (h_le_hyp_1782 (by norm_num))
  obtain ⟨f, lam, P, h_step_hyp_26672, hf, hP, val_fld_4140⟩ := MatrixLinearNs2866.matrix_linear_prop_of_discr_finrank_lem hG (b := H^[3] b)
    (Φ := s.CoreArithmeticStruct60) (S := C.mvpolyPolyDef_368 hT) (E := X.SchemesCurvesStruct118 k.1) (k := k.1) (u := u) (B := s.logSumDef_4)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans h_mem_hyp_2858)) h_le_hyp_7018 hdisc (C.witt_subspace_prop_lem_730 hT k.1) hli h_mem_hyp_2074 matrix_linear_mem_lem_1702
  have hQ : jump^[2] G (H^[3] b) ≤ jump^[5] G b :=
    mvpoly_poly_ideal_exists_lem_42 4 (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.polynomial_rings_le_lem_1932.trans matrix_eq_zero_lem_168
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, matrix_linear_prop_of_inf_place_submodule_lem h_step_hyp_26672 ?_ fun v x => MatrixLinearNs2866.abs_iff_lem x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have h_step_hyp_23492 : ∀ c, (coreArithmeticDef_1356 X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.core_arithmetic_le_lem_6656 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (SchemesCurvesNs262.MatrixLinearNs2534.card_sum_eq_lem hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (h_le_hyp_1782 (by norm_num))) h_step_hyp_23492 fun c => (hu1 c).mono (h_le_hyp_1782 (by norm_num))).mono ?_
    refine mvpoly_poly_ideal_exists_lem_42 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.core_arithmetic_le_lem_386 (n := 2) (by norm_num) le_rfl).trans (hG.core_arithmetic_le_lem_2706 1 3 _)
  · obtain ⟨hpos, diff_on_diff_exists_lem_8⟩ := val_fld_4140 a
    refine ⟨hpos, diff_on_diff_exists_lem_8.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
