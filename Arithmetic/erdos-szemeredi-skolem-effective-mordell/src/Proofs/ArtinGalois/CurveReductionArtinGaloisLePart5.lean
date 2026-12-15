module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart9
public import Proofs.ArtinGalois.CurveReductionAbsEq1458
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.CurveReductionSumMem1760
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLtPart3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} {C : ArtinGaloisNs1470 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem artin_galois_le_lem_2936 {H : ℕ → ℕ} (hH : CoreArithmeticNs3170 H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ H^[i] b) (hN : C.ArtinGaloisNs666 A N u)
    (hu : C.IsArtinGaloisEqPred1774 J A (H^[i] b) u) : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size N ≤ H^[i + 60] b := by
  have IsPolyCoeffNatDegLePred6 : N.degree < (C.G A).natDegree := by
    rw [(C.schemes_curves_mem_lem_198 A).coeff_nat_deg_eq_lem s.σ.two_le]
    exact hN.degree_lt
  have hu' : CombinatoricsGraphNs782 X.F J (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (H^[i] b)
      (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N) := by
    rw [hN.eq]
    exact hu
  exact ArtinGaloisNs1122.core_arithmetic_le_of_deg_nat_deg_lem hH (C.schemes_curves_mem_lem_198 A).artin_galois_eq_lem_3658 hE IsPolyCoeffNatDegLePred6 hu'

variable (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (h : C.ArtinGaloisNs30 J b)
  {A B : s.σ.Γ} {P : CoreArithmeticNs244 X.F} (hP : C.ArtinGaloisNs1794 A B P)
include hG hs h

omit hs in
theorem ArtinGaloisNs30.artin_galois_le_lem_1658 {N : X.F[X][Y]} {u : X.K} (hN : C.ArtinGaloisNs666 A N u) (hu : C.IsArtinGaloisEqPred1774 J A b u) :
    (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size N ≤ jump G b :=
  hG.core_arithmetic_le_lem_386 (n := 0 + 60) (by norm_num) (artin_galois_le_lem_2936 hG (i := 0) (h.mvpolyPolyDef_636 A) hN hu)

include hP

omit hs in
theorem ArtinGaloisNs30.artin_galois_le_lem_346 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.num ≤ jump^[2] G b := by
  have hH := hG.abs_le_lem_2052 1
  have h1 : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[1] b) (C.matrixDef_20 A) := h.matrixDef_20 hG A A
  have h0 : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[1] b) (C.artinGaloisDef_1590 A B 1) := (h.ratio A B 1).mono (hH.core_arithmetic_le_lem_78 1 le_rfl)
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ (jump^[1] G)^[2] b := hH.core_arithmetic_le_lem_78 2 (h.mvpolyPolyDef_636 A)
  exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 2 + 60) (by norm_num)
    (artin_galois_le_lem_2936 hH hE hP.num (CombinatoricsGraphNs782.mul hH h0 h1))

omit hs in
theorem ArtinGaloisNs30.artin_galois_le_lem_2590 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.den ≤ jump^[2] G b := by
  have hH := hG.abs_le_lem_2052 1
  have h1 : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[1] b) (C.matrixDef_20 A) := h.matrixDef_20 hG A A
  have h0 : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[1] b) (C.artinGaloisDef_1590 A B 0) := (h.ratio A B 0).mono (hH.core_arithmetic_le_lem_78 1 le_rfl)
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ (jump^[1] G)^[2] b := hH.core_arithmetic_le_lem_78 2 (h.mvpolyPolyDef_636 A)
  exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 2 + 60) (by norm_num)
    (artin_galois_le_lem_2936 hH hE hP.den (CombinatoricsGraphNs782.mul hH h0 h1))

theorem ArtinGaloisNs30.artin_galois_le_lem_118 : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.n ≤ jump G b := by
  rw [hP.n_eq]
  have hpd : s.σ.coreArithmeticDef_362 ≤ G^[0 + 3] b := hs.model.core_arithmetic_le_lem_2126 (i := 0) hG
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ G^[3] b := hG.core_arithmetic_le_lem_78 3 (h.mvpolyPolyDef_636 A)
  have hd : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (C.matrix_linear_eq_lem_10600 A) ≤ G^[3 + 9] b := (coreArithmeticDef_1356 X.F J).linear_recurrence_le_lem_50 hG hpd hE
  have hk : s.artinGaloisDef_754 ≤ G^[3 + 9] b := hG.up (hs.core_arithmetic_le_lem_5576 (i := 0) hG) (by norm_num)
  exact hG.core_arithmetic_le_lem_386 (n := 3 + 9 + 1) (by norm_num) ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG hd hk)

theorem ArtinGaloisNs30.artin_galois_le_lem_890 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.prop_fld_1980 ≤ jump^[2] G b := by
  have hH := hG.abs_le_lem_2052 1
  have hn : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.n ≤ (jump^[1] G)^[1] b := h.artin_galois_le_lem_118 hG hs hP
  have hx : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[0 + 1] b) (C.artinGaloisDef_1550 A) := CombinatoricsGraphNs782.left hH
  have ha := CombinatoricsGraphNs782.aeval hH hx hn
  have hpd : s.σ.coreArithmeticDef_362 ≤ (jump^[1] G)^[1] b :=
    hG.core_arithmetic_le_lem_386 (n := 0 + 3) (by norm_num) (hs.model.core_arithmetic_le_lem_2126 (i := 0) hG)
  have h1 : C.IsArtinGaloisEqPred1774 J A ((jump^[1] G)^[1] b) (C.matrixDef_20 A) := h.matrixDef_20 hG A A
  have hp := CombinatoricsGraphNs782.pow hH h1 hpd
  have hq := CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hH ha (hp.up hH (by norm_num))
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ (jump^[1] G)^[1 + 5 + 1] b := hH.core_arithmetic_le_lem_78 _ (h.mvpolyPolyDef_636 A)
  exact hG.core_arithmetic_le_lem_1664 (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (artin_galois_le_lem_2936 hH hE hP.polar hq)

theorem ArtinGaloisNs30.artin_galois_le_lem_2258 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.χ ≤ jump^[3] G b := by
  rw [hP.eqn]
  have hH := hG.abs_le_lem_2052 2
  have h_step_hyp_15650 : jump G b ≤ (jump^[2] G)^[1] b := hG.core_arithmetic_le_lem_5392 (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.coreArithmeticDef_362 ≤ (jump^[2] G)^[1] b :=
    (hG.core_arithmetic_le_lem_386 (n := 0 + 3) (by norm_num) (hs.model.core_arithmetic_le_lem_2126 (i := 0) hG)).trans h_step_hyp_15650
  have h0 : C.IsArtinGaloisEqPred1774 J A ((jump^[2] G)^[1] b) (C.artinGaloisDef_1590 A B 0) := (h.ratio A B 0).mono (hH.core_arithmetic_le_lem_78 1 le_rfl)
  have h1 : C.IsArtinGaloisEqPred1774 J A ((jump^[2] G)^[1 + 1] b) (C.matrixDef_20 B) := (h.matrixDef_20 hG A B).mono (h_step_hyp_15650.trans (hH.up le_rfl (by norm_num)))
  have hu : C.IsArtinGaloisEqPred1774 J A ((jump^[2] G)^[1 + 1 + 1] b) (C.artinGaloisDef_350 A B) :=
    CombinatoricsGraphNs782.mul hH (CombinatoricsGraphNs782.pow hH h0 hpd) h1
  have hb : b ≤ (jump^[2] G)^[3] b := hH.core_arithmetic_le_lem_78 3 le_rfl
  have hc := ArtinGaloisNs30.core_arithmetic_le_lem_6306 hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.artin_galois_eq_lem_9900 A B).1
  exact hG.core_arithmetic_le_lem_1664 (k := 2) (n := 3 + 1) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 2) le_rfl hc)

theorem ArtinGaloisNs30.artin_galois_le_lem_1162 : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (P.coeffDef_66 ^ s.artinGaloisDef_754) ≤ jump^[4] G b := by
  have hH := hG.abs_le_lem_2052 3
  have hχ : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.χ ≤ (jump^[3] G)^[1] b := h.artin_galois_le_lem_2258 hG hs hP
  have hc0 : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (P.χ.coeff 0) ≤ (jump^[3] G)^[1 + 1] b :=
    (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hH hχ 0
  have hc : (coreArithmeticDef_1356 X.F J).size P.lcInv ≤ (jump^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, ArtinGaloisNs1470.coeffDef_88, core_arithmetic_le_lem_1478, ← hP.eqn]
    exact (coreArithmeticDef_1356 X.F J).coeff_abs_le_of_finrank_lem hH hc0 _
  have hm : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.coeffDef_66 ≤ (jump^[3] G)^[3 + 1] b :=
    (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hH ((coreArithmeticDef_1356 X.F J).core_arithmetic_le_lem_4586 hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.artinGaloisDef_754 ≤ (jump^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.core_arithmetic_le_lem_5392 (k := 1)
      (hG.core_arithmetic_le_lem_386 (n := 0 + 5) (by norm_num) (hs.core_arithmetic_le_lem_5576 (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.core_arithmetic_le_lem_1664 (k := 3) (n := 3 + 1 + 1) (by norm_num) ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hH hm hk)

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
