module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart5
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart10
public import Proofs.CoreArithmetic.CurveReductionMapCoreArithmetic2662
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart8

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
  {A B : s.σ.Γ} {P : CoreArithmeticNs244 X.F} (hP : C.ArtinGaloisNs1794 A B P)
include hG hs h

theorem ArtinGaloisNs30.artin_galois_le_lem_3722 {f : CoreArithmeticStruct508 s.σ.g → X.K} {t : CoreArithmeticNs1012 s X.F} (ht : C.ArtinGaloisNs766 f t)
    (hf : ∀ a, X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) a.1.1 b (f a)) (A : s.σ.Γ) (a : CoreArithmeticStruct508 s.σ.g) :
    (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (t.coreArithmeticDef_472 A (s.basis a) %ₘ t.mvpolyPolyDef_636 A) ≤ jump^[4] G b := by
  rw [ht.mvpolyPolyDef_636 A]
  set N := t.coreArithmeticDef_472 A (s.basis a)
  have hu : aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N = (C.matrixDef_10 (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.coreArithmeticDef_472 A a
    obtain ⟨-, hinv⟩ := C.witt_subspace_ne_zero_lem_286 (.inl A)
    change _ = f a * (C.matrixDef_20 A ^ s.σ.coreArithmeticDef_362 * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) X.x) ^ a.1.1
    change matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) X.x * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 A) = 1 at hinv
    calc aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N
        = aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N *
            (matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) X.x * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N * matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 A) ^ a.1.1) *
            matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) X.x ^ a.1.1 := by ring
      _ = f a * C.matrixDef_20 A ^ (a.1.1 * s.σ.coreArithmeticDef_362) * matrixLinearDef_196 X.F (C.artinGaloisDef_1550 A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.coreArithmeticDef_362]; ring
  have hk : a.1.1 ≤ G^[5] b := exp_le_lem_82 hG (i := 0) hs.model.genus a.1
  have h_le_hyp_14844 : b ≤ G^[5] b := hG.core_arithmetic_le_lem_262 5 b
  have matrixLinearDef_1304 := ArtinGaloisNs30.triv hG (hs.mono h_le_hyp_14844) (h.mono h_le_hyp_14844) A (.inl A) hk ((hf a).mono h_le_hyp_14844)
  have hH := hG.abs_le_lem_2052 3
  have h5 : G^[5] b ≤ jump^[3] G b := hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : jump^[3] G (G^[5] b) ≤ (jump^[3] G)^[2] b := by
    exact hH.1 h5
  have h_step_hyp_47216 : C.IsArtinGaloisEqPred1774 J A ((jump^[3] G)^[2] b) (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) N) := by
    rw [hu]
    exact matrixLinearDef_1304.mono hmono
  have h_step_hyp_26672 := ArtinGaloisNs30.artin_galois_le_lem_1658 hG (h.mono (hH.core_arithmetic_le_lem_262 2 b)) (C.artin_galois_prop_lem_1964 A N) h_step_hyp_47216
  exact hG.core_arithmetic_le_lem_1664 (n := 3) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 1) (by norm_num) h_step_hyp_26672)

include hP

theorem ArtinGaloisNs30.artin_galois_le_lem_2210 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.prop_fld_684 ≤ jump^[5] G b := by
  have hH := hG.abs_le_lem_2052 4
  have hn : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.n ≤ (jump^[4] G)^[1] b :=
    hG.core_arithmetic_le_lem_5392 (k := 1) (ArtinGaloisNs30.artin_galois_le_lem_118 hG hs h hP) (by norm_num)
  have hpn : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (P.coeffDef_66 ^ s.artinGaloisDef_754) ≤ (jump^[4] G)^[1] b :=
    ArtinGaloisNs30.artin_galois_le_lem_1162 hG hs h hP
  have hden : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.den ≤ (jump^[4] G)^[1] b :=
    hG.core_arithmetic_le_lem_5392 (k := 2) (ArtinGaloisNs30.artin_galois_le_lem_2590 hG h hP) (by norm_num)
  have hnum : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size P.num ≤ (jump^[4] G)^[1] b :=
    hG.core_arithmetic_le_lem_5392 (k := 2) (ArtinGaloisNs30.artin_galois_le_lem_346 hG h hP) (by norm_num)
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G A) ≤ (jump^[4] G)^[1] b := hG.computable_le_lem_6 4 (h.mvpolyPolyDef_636 A)
  have hW := (coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_1010 hH hE hden hnum
  have hp := (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hH hn hpn
  have hx : CombinatoricsGraphNs782 X.F J (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) ((jump^[4] G)^[1 + 1] b) (C.artinGaloisDef_1550 A) :=
    CombinatoricsGraphNs782.left hH
  have ha := CombinatoricsGraphNs782.aeval hH hx hp
  have hw : CombinatoricsGraphNs782 X.F J (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) ((jump^[4] G)^[1 + 20] b)
      (aevalAeval (C.artinGaloisDef_1550 A) (C.artinGaloisDef_428 A) (polynomial_rings_eq_lem_1032 (C.G A) P.den P.num)) :=
    CombinatoricsGraphNs782.eval hW
  have hd := CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hH (CombinatoricsGraphNs782.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have h_step_hyp_26672 := ArtinGaloisNs30.artin_galois_le_lem_1658 hG (h.mono (hH.core_arithmetic_le_lem_262 _ b)) hP.wronskian hd
  exact hG.core_arithmetic_le_lem_1664 (n := 1 + 20 + 1 + 1) (by norm_num) (hG.core_arithmetic_le_lem_6656 (k := 1) (by norm_num) h_step_hyp_26672)

theorem ArtinGaloisNs30.artin_galois_le_lem_3768 (hm : (C.polyCoeffDef_4 A B).Monic) : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.a ≤ jump^[5] G b := by
  have hH := hG.abs_le_lem_2052 4
  have h_step_hyp_18768 : (P.coeffDef_66 ^ s.artinGaloisDef_754).Monic := by
    rw [hP.artin_galois_eq_lem_7540]
    exact hm.pow _
  have hn : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size P.n ≤ (jump^[4] G)^[1] b :=
    hG.core_arithmetic_le_lem_5392 (k := 1) (ArtinGaloisNs30.artin_galois_le_lem_118 hG hs h hP) (by norm_num)
  have hpn : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size (P.coeffDef_66 ^ s.artinGaloisDef_754) ≤ (jump^[4] G)^[1] b :=
    ArtinGaloisNs30.artin_galois_le_lem_1162 hG hs h hP
  exact hG.core_arithmetic_le_lem_1664 (n := 1 + 16) (by norm_num) (core_arithmetic_le_of_deg_lem_2 hH h_step_hyp_18768 hP.degree_lt hP.artin_galois_eq_lem_1140 hpn hn)

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
