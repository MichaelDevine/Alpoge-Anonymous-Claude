import Proofs.CoreArithmetic.XCoreArithmeticNs1856
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.PolynomialRingsNs736ArtinGalois426
import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.EAbsExists132
import Proofs.ArtinGalois.PolynomialRingsNs78ArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticNs2568ArtinGaloisEq
import Proofs.MatrixLinear.TMatrixLinearNs1734

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura ArtinGaloisNs2270 MatrixLinearNs2236 Matrix
open J (core_arithmetic_le_lem_8)
section
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsMvpolyPolyDerivEventuallyPred2 := PolynomialRingsNs736.ComplexAnalyticNs36 F fun D _ b => CombinatoricsGraphNs140 D b ∧ IsAbsExistsPred154 D b ∧ CoreArithmeticNs2530 b (coreArithmeticDef_2108 (1 + D.n + D.n))
def IsCoreArithmeticLePred292 : Prop := ∀ D n R, MatrixLinearNs1292.ArtinGaloisNs72 R D → n ≤ R → CoreArithmeticNs2530 (F R) (coreArithmeticDef_2258 S D n) ∧ CoreArithmeticNs2530 (F R) (IsLogExistsPred48 S D) ∧ CoreArithmeticNs2530 (F R) (coreArithmeticDef_2650 S D)
def coreArithmeticDef_2844 := X.IsArtinGaloisIffPred72 F (coreArithmeticDef_2454 S)
def coreArithmeticDef_2694 := X.IsArtinGaloisIffPred72 F (artinGaloisDef_1224 S)
def IsCoreArithmeticLePred492 : Prop := ∀ D n R, MatrixLinearNs1292.ArtinGaloisNs72 R D → n ≤ R → CoreArithmeticNs2530 (F R) (coreArithmeticDef_670 S D n)
end
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {R a b j n : ℕ} {P : ℕ → Prop}
theorem CoreArithmeticNs2530.up (h : CoreArithmeticNs2530 a P) (l : a ≤ b) : CoreArithmeticNs2530 b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem CoreArithmeticNs2530.matrix_linear_le_lem_32 (g : PolynomialRingsNs712 F) (i k : ℕ) (h : CoreArithmeticNs2530 (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : CoreArithmeticNs2530 (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem absSumDef_8 (g : PolynomialRingsNs712 F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.abs_le_of_mono_lem_12 g l R
theorem artinGaloisDef_132 (h : MatrixLinearNs1292.ArtinGaloisNs72 R D) : ArtinGaloisNs818 D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.matrix_linear_eq_lem_14106.2.2.1.1
theorem core_arithmetic_le_lem_4242 (h : MatrixLinearNs1292.ArtinGaloisNs72 R D) : W.IsPolynomialRingsNeZeroPred D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.matrix_linear_eq_lem_14106.1.cut.matrix_linear_eq_lem_14106.1
theorem witt_subspace_eq_lem_2366 (nm : ExplicitInequalities F S) (s : ArtinGaloisNs818 D R) (l : F R ≤ b) : IsPolyCardExistsPred S D b := by
  obtain ⟨r, ⟨k, abs_exists_lem_148, -, linear_recurrence_eq_lem_476, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, abs_exists_lem_148.trans l, linear_recurrence_eq_lem_476, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => PolynomialRingsNs1568.K.witt_subspace_eq_lem_792 (CoreArithmeticNs3740.J.polynomial_rings_eq_of_mvpoly_poly_lem_42 f p) e⟩⟩
theorem CoreArithmeticNs3754.mvpolyPolyDef_720 (h : CoreArithmeticNs3754 S D n R) : IsDetExistsPred2 S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem core_arithmetic_eq_lem_20334 (el : IsCoreArithmeticExistsPred96) (s : ArtinGaloisNs818 D R) : CoreArithmeticNs2530 (A 11 R) (coreArithmeticDef_2108 (1 + D.n + D.n)) := by
  have abs_lt_lem_418 := s.1
  have := s.2.1.1
  exact IsMatrixLinearLePred (el _ (A 2 R) (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply mu abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
theorem core_arithmetic_eq_lem_19146 (el : IsCoreArithmeticExistsPred96) (eq : artinGaloisDef_426) (s : ArtinGaloisNs818 D R) : CoreArithmeticNs2530 (A 41 R) (coreArithmeticDef_1822 D) :=
  IsMatrixLinearLePred (eq D _ (matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) (artin_galois_le_lem_1416 (matrix_linear_le_lem_2262 s (IsIdealAbsExistsPred le_rfl))) (core_arithmetic_eq_lem_20334 el s))

theorem core_arithmetic_eq_lem_1938 (el : IsCoreArithmeticExistsPred96) (eq : artinGaloisDef_426) (g : PolynomialRingsNs712 F) : PolynomialRingsNs736.artinGaloisDef_426 (IsCombinatoricsGraphLePred60 F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := core_arithmetic_eq_lem_19146 el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have abs_lt_lem_418 := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.mvpoly_poly_ideal_eq_zero_lem_10, v.aut⟩
theorem mvpoly_poly_tot_deg_le_lem_236 (matrix_linear_le_lem_2338 : MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (el : IsCoreArithmeticExistsPred96) (ke : IsFinrankLePred12) (pi : IsCoreArithmeticEqPred358) (eq : artinGaloisDef_426) (g : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : coreArithmeticDef_964 F) (pt : coreArithmeticDef_1406 F) : IsMvpolyPolyDerivEventuallyPred2 (IsCombinatoricsGraphLePred60 F) :=
  fun D R b s l => by
  have l1 := (absSumDef_8 g R 1 99).trans l
  have s1 := matrix_linear_le_lem_2262 s (core_arithmetic_le_lem_8 g R)
  exact ⟨⟨s1.1.trans l1, artin_galois_le_lem_1416 (matrix_linear_le_lem_2262 s1 l1), matrix_linear_exists_lem_470 D R b s l1, (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 0 99 (matrix_linear_le_lem_2338 D R s.1 (artin_galois_le_lem_1416 s))).up l,
    (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (pi ke D _ s1.1 (artin_galois_le_lem_1416 s1) (pt D R _ s le_rfl))).up l, (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 0 99 (core_arithmetic_eq_lem_19146 el eq s)).up l⟩, pt D R b s l1,
    (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 0 99 (core_arithmetic_eq_lem_20334 el s)).up l⟩
theorem core_arithmetic_eq_lem_17678 (g : PolynomialRingsNs712 F) (ws : X.CoreArithmeticNs3754 F S) (c : MatrixLinearNs1292.ArtinGaloisNs72 R D) (l : n ≤ R) : CoreArithmeticNs3754 S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (core_arithmetic_le_lem_8 g R)) le_add_self (st' (j := 1) g 0 1 (ArtinGaloisNs2270.ad (j := 0) (artinGaloisDef_132 c).1 l (artinGaloisDef_132 c).2.1.1))
theorem core_arithmetic_eq_lem_19758 (hasDerivDef_8 : CardCoeffStruct2 S) (core_arithmetic_eq_lem_15206 : CoreArithmeticNs1250 S) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (matrixLinearDef_666 : X.CoreArithmeticNs1856 F) (ws : X.CoreArithmeticNs3754 F S) (sp : PolynomialRingsNs1402.CoreArithmeticNs1074 F) : IsCoreArithmeticLePred292 (IsCombinatoricsGraphLePred60 F) S :=
  fun D n R c l => by
  have s := artinGaloisDef_132 c
  have s2 := matrix_linear_le_lem_2262 s (absSumDef_8 g R 0 2)
  have core_arithmetic_le_lem_6338 : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have val_mem_lem_44 := matrix_linear_le_lem_2262 s (IsIdealAbsExistsPred (j := 16) (absSumDef_8 g R 0 7))
  have z := hasDerivDef_8 D _ _ (A 7 (F^[7] R)) s2.1 (artin_galois_le_lem_1416 s2) (witt_subspace_eq_lem_2366 nm s (absSumDef_8 g R 1 2)) (CoreArithmeticNs2530.up (matrixLinearDef_666 _ R s.1 s.2.1.1) (absSumDef_8 g R 1 2)) (core_arithmetic_eq_lem_17678 g ws c l)
    (IsIdealAbsExistsPred (core_arithmetic_le_lem_6338.trans (absSumDef_8 g R 5 7))) fun y h => artin_galois_prop_lem_1896 g nm sp (matrix_linear_le_lem_2262 s (absSumDef_8 g R 0 5)) (MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 h core_arithmetic_le_lem_6338)
  rw [core_arithmetic_le_lem_2860] at z
  obtain ⟨a1, a2, a3⟩ := core_arithmetic_eq_lem_15206 D n _ c.core_arithmetic_eq_lem_15082 val_mem_lem_44.1 (artin_galois_le_lem_1416 val_mem_lem_44) z
  exact ⟨CoreArithmeticNs2530.matrix_linear_le_lem_32 g 7 99 (IsMatrixLinearLePred (i := 46) a1), CoreArithmeticNs2530.matrix_linear_le_lem_32 g 7 99 (IsMatrixLinearLePred (i := 46) a2), CoreArithmeticNs2530.matrix_linear_le_lem_32 g 7 99 (IsMatrixLinearLePred (i := 56) a3)⟩
theorem core_arithmetic_eq_lem_17526 (core_arithmetic_eq_lem_15206 : IsCoreArithmeticLePred292 F S) : X.coreArithmeticDef_360 F S := fun D R c => (core_arithmetic_eq_lem_15206 D 0 R c R.zero_le).2.1
theorem ExpStruct28 (fr : ConvexMeasureStruct12) (h : IsCardExistsPred134 S) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (mvpoly_poly_eq_lem_1152 : coreArithmeticDef_1404 S F) (core_arithmetic_eq_lem_15206 : IsCoreArithmeticLePred292 F S) : X.IsCardExistsPred134 (IsCombinatoricsGraphLePred60 F) S := fun D R c =>
  have s := matrix_linear_le_lem_2262 (artinGaloisDef_132 c) (core_arithmetic_le_lem_8 g R)
  CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (h fr D _ s.1 s.2.1.1 (witt_subspace_eq_lem_2366 nm (artinGaloisDef_132 c) le_rfl) (mvpoly_poly_eq_lem_1152 D R _ (artinGaloisDef_132 c) le_rfl) (core_arithmetic_eq_lem_15206 D 0 R c R.zero_le).2.2)
theorem zmodZmodDef_192 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (ch : IsCoreArithmeticEqPred1166) (matrixDef_726 : IsCoreArithmeticEqPred1726) (tr : IsMatrixLinearExistsPred306) (ta : IsMatrixLinearIffPred98) (h : artinGaloisDef_446 S) (g : PolynomialRingsNs712 F) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) (ws : X.CoreArithmeticNs3754 F S) :
    X.artinGaloisDef_446 (IsCombinatoricsGraphLePred60 F) := fun D R c => by
  have s := artinGaloisDef_132 c
  have abs_lt_lem_418 := s.1
  have := s.2.1.1
  have := det_le_lem_40 abs_lt_lem_418 (artin_galois_le_lem_1416 s)
  obtain ⟨d1, -, d2⟩ := mvpoly_poly_tot_deg_le_lem_236 D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (core_arithmetic_le_lem_4242 c) abs_lt_lem_418 ‹_› (absSumDef_8 g R 0 6) (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 6 (tr matrixDef_726 D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), CoreArithmeticNs2568.artin_galois_eq_lem_10108 D (core_arithmetic_le_lem_4242 c)⟩ fun f _ =>
      ⟨CoreArithmeticNs2530.up (CoreArithmeticNs2568.PolynomialRingsNs402.combinatorics_graph_eq_lem_5680 f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)),
        CoreArithmeticNs2530.up (CoreArithmeticNs2568.MatrixLinearNs1282.det_exists_lem_52 artinGaloisDef_260 CoreArithmeticNs2568.MatrixLinearNs1282.matrix_linear_eq_zero_lem_1312 D (core_arithmetic_le_lem_4242 c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact IsIdealAbsExistsPred ‹_› | exact up ‹_› | exact IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply ArtinGaloisNs2270.ad abs_lt_lem_418 | apply core_arithmetic_le_lem_90 abs_lt_lem_418 | apply tensorPower abs_lt_lem_418 | apply linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))⟩
  have h_eq_hyp_860 := matrix_linear_le_lem_2262 s (absSumDef_8 g R 0 9)
  exact CoreArithmeticNs2530.matrix_linear_le_lem_32 g 9 99 (h D n _ c.core_arithmetic_eq_lem_15082 h_eq_hyp_860.1 (artin_galois_le_lem_1416 h_eq_hyp_860) (l.trans (absSumDef_8 g R 6 9)) (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 6 9 t)
    (core_arithmetic_eq_lem_17678 g ws (c.mono (absSumDef_8 g R 0 7)) (l.trans (absSumDef_8 g R 6 7))).mvpolyPolyDef_720)
theorem core_arithmetic_prop_lem_1102 (fr : ConvexMeasureStruct12) (dg : IsCoreArithmeticEqPred860 S) (mvpolyPolyIdealDef_142 : IsCoreArithmeticEqPred242 S) (h : IsAbsExistsPred96 S) (g : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) (ws : X.CoreArithmeticNs3754 F S)
    (matrix_linear_le_lem_2338 : X.IsCardExistsPred134 F S) : coreArithmeticDef_2844 (IsCombinatoricsGraphLePred60 F) S := fun D R c =>
  have s := artinGaloisDef_132 c
  have d := (mvpoly_poly_tot_deg_le_lem_236 D R _ s le_rfl).1
  CoreArithmeticNs2530.matrix_linear_le_lem_32 g 6 99 (h fr D _ (mvpoly_poly_tot_deg_le_lem_236 D R _ s (absSumDef_8 g R 1 6)).1 (witt_subspace_eq_lem_2366 nm s (absSumDef_8 g R 1 6))
    (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 6 (dg fr D _ c.core_arithmetic_eq_lem_15082 d (ws D _ R c le_rfl s.2.1.1).mvpolyPolyDef_720)) (CoreArithmeticNs2530.up (matrix_linear_le_lem_2338 D R c) (absSumDef_8 g R 1 6)) (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 6 (mvpolyPolyIdealDef_142 D _ d)))
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (ke : IsFinrankLePred12) (h : CardStruct2 S) (g : PolynomialRingsNs712 F) (mvpoly_poly_tot_deg_le_lem_236 : IsMvpolyPolyDerivEventuallyPred2 F) (mvpolyPolyDef_720 : coreArithmeticDef_2844 F S) (pt : finrankDef_22 S F) : coreArithmeticDef_2694 (IsCombinatoricsGraphLePred60 F) S := fun D R c =>
  CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 99 (h ke D _ (mvpoly_poly_tot_deg_le_lem_236 D R _ (artinGaloisDef_132 c) le_rfl).1 (mvpolyPolyDef_720 D R c) (pt D R _ (artinGaloisDef_132 c) le_rfl))
theorem matrix_linear_eq_zero_lem_392 (matrixDef_332 : IsMvpolyPolyLogHeightExistsPred6 S) (h : IsCoprimeAbsExistsPred6 S) (g : PolynomialRingsNs712 F) (nu : X.CoreArithmeticNs938 F) (ch : X.IsPolynomialRingsNeZeroPred40 F) (ta : X.artinGaloisDef_846 F) (core_arithmetic_eq_lem_15206 : IsCoreArithmeticLePred292 F S) : IsCoreArithmeticLePred492 (IsCombinatoricsGraphLePred60 F) S :=
  fun D n R c l =>
  have b := (artinGaloisDef_132 c).1
  have s := matrix_linear_le_lem_2262 (artinGaloisDef_132 c) (absSumDef_8 g R 0 8)
  CoreArithmeticNs2530.matrix_linear_le_lem_32 g 8 99 (h D n _ c.core_arithmetic_eq_lem_15082 s.1 s.2.1.1 ((core_arithmetic_eq_lem_15206 D n R c l).1.up (absSumDef_8 g R 1 8)) (CoreArithmeticNs2530.matrix_linear_le_lem_32 g 1 8 (matrixDef_332 n _ (b.trans (core_arithmetic_le_lem_8 g R))
    (l.trans (core_arithmetic_le_lem_8 g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((core_arithmetic_eq_lem_15206 D n R c l).2.2.up (absSumDef_8 g R 1 8)))
end PureShimuraBounds.PolynomialRingsNs78
