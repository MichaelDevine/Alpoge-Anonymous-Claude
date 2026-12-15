module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart26
import Proofs.CombinatoricsGraph.CurveReductionSumMem1760
import Proofs.CoreArithmetic.CurveReductionCoreArithmetic1280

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

omit hs h in
private theorem artin_galois_le_lem_3278 {x n k : ℕ} (hn : n ≤ 10 ^ 9) (hk : 1 ≤ k) (hx : x ≤ G^[n] b) :
    x ≤ jump^[k] G b :=
  hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 hn hx) hk

omit hs in
private theorem artin_galois_prop_lem_78 {c : s.σ.Γ} {w : X.K} {i : ℕ} (hw : C.IsArtinGaloisEqPred1774 J c (G^[i] b) w) (c' : s.σ.Γ) :
    C.IsArtinGaloisEqPred1774 J c' (G^[i + 11] b) w :=
  CombinatoricsGraphNs782.trans hG hw ((h.artinGaloisDef_1550 c' c).mono (hG.core_arithmetic_le_lem_78 i le_rfl)) ((h.artinGaloisDef_428 c' c).mono (hG.core_arithmetic_le_lem_78 i le_rfl))

omit hs in
private theorem artin_galois_eq_lem_8796 (c c' : s.σ.Γ) : C.IsArtinGaloisEqPred1774 J c (G^[14] b) (C.matrixDef_20 c') :=
  CombinatoricsGraphNs782.poly_prop_lem hG (i := 4) ((h.artinGaloisDef_1550 c c').mono (hG.core_arithmetic_le_lem_78 4 le_rfl))
    ((h.artinGaloisDef_428 c c').mono (hG.core_arithmetic_le_lem_78 4 le_rfl)) ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG (i := 0) (h.mvpolyPolyDef_636 c'))

omit hs in
theorem ArtinGaloisNs30.matrixDef_20 (c c' : s.σ.Γ) : C.IsArtinGaloisEqPred1774 J c (jump G b) (C.matrixDef_20 c') :=
  (artin_galois_eq_lem_8796 hG h c c').mono (artin_galois_le_lem_3278 hG (k := 1) (by norm_num) le_rfl le_rfl)

omit hs in
private theorem abs_eq_lem_286 (c : s.σ.Γ) (η : s.CoreArithmeticStruct60) : C.IsArtinGaloisEqPred1774 J c (G^[7] b) (C.schemesCurvesDef_380 η) := by
  rcases η with c' | v
  · exact (h.artinGaloisDef_1550 c c').mono (hG.core_arithmetic_le_lem_78 7 le_rfl)
  · have hπ : C.IsArtinGaloisEqPred1774 J c (G^[5] b) (aeval (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) C.π) :=
      CombinatoricsGraphNs782.aeval hG (i := 0) (h.artinGaloisDef_1550 c _) h.poly
    have ha : (coreArithmeticDef_1356 X.F J).size (C.a v.1.2.1) ≤ G^[5] b := hG.core_arithmetic_le_lem_78 5 (h.value _)
    have hd : (coreArithmeticDef_1356 X.F J).size (C.a v.1.2.2 - C.a v.1.2.1) ≤ G^[6] b :=
      hG.up ((coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_32 hG (i := 0) (h.value _) (h.value _)) (by omega)
    exact CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG (CombinatoricsGraphNs782.core_arithmetic_prop_lem_12 hG hπ (CombinatoricsGraphNs782.const ha)) (CombinatoricsGraphNs782.const hd)

private theorem abs_eq_lem_1162 (c : s.σ.Γ) (η : s.CoreArithmeticStruct60) : C.IsArtinGaloisEqPred1774 J c (G^[15] b) (C.IsAbsLtPred36 η) := by
  rcases η with c' | v
  · exact CombinatoricsGraphNs782.pow hG (artin_galois_eq_lem_8796 hG h c c') (hG.up (hs.model.core_arithmetic_le_lem_2126 hG (i := 0)) (by omega))
  · have hr : ∀ q, (coreArithmeticDef_1356 X.F J).size (WittSubspaceNs32.wittSubspaceDef_328 C.a q) ≤ G^[2] b := fun q => by
      unfold WittSubspaceNs32.wittSubspaceDef_328
      exact (core_arithmetic_le_lem_986 _ _).trans (hG.log_le_lem_14 ((coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_32 hG (i := 0) (h.value _) (h.value _))
        ((coreArithmeticDef_1356 X.F J).combinatorics_graph_le_lem_32 hG (i := 0) (h.value _) (h.value _)))
    have hp := (coreArithmeticDef_1356 X.F J).combinatorics_graph_le_of_card_lem_10 hG (hG.up (hG.card_le_lem_784 (i := 0) hs.branch.values) (by omega)) hr v
    exact (CombinatoricsGraphNs782.aeval hG (i := 7) (abs_eq_lem_286 hG h c (.inr v)) hp).mono (hG.up le_rfl (by omega))

private theorem artin_galois_prop_lem_2544 (c : s.σ.Γ) (η : s.CoreArithmeticStruct60) {k : ℕ} (hk : k ≤ G^[5] b) {t : X.K}
    (ht : X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) k (G^[5] b) t) : C.IsArtinGaloisEqPred1774 J c (G^[55] b) ((C.matrixDef_10 η).triv k t) := by
  have hE : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G s.σ.polynomial_rings_eq_lem_6236) ≤ G^[15] b := hG.core_arithmetic_le_lem_78 15 (h.mvpolyPolyDef_636 _)
  have hr := (C.schemes_curves_mem_lem_198 s.σ.polynomial_rings_eq_lem_6236).artin_galois_eq_lem_3658.core_arithmetic_prop_lem_1566 hG hE (matrixLinearDef_196 X.F X.x)
    ((abs_eq_lem_286 hG h s.σ.polynomial_rings_eq_lem_6236 η).mono (hG.up le_rfl (by omega)))
  have hk' : k ≤ G^[41] b := hG.up hk (by omega)
  have hM : C.IsArtinGaloisEqPred1774 J s.σ.polynomial_rings_eq_lem_6236 (G^[41] b) (C.IsAbsLtPred36 η) :=
    (abs_eq_lem_1162 hG hs h s.σ.polynomial_rings_eq_lem_6236 η).mono (hG.up le_rfl (by omega))
  have hw := CombinatoricsGraphNs782.mul hG (i := 43)
    (CombinatoricsGraphNs782.mul hG (i := 42) (ht.small.mono (hG.up le_rfl (by omega))) (CombinatoricsGraphNs782.pow hG hM hk'))
    ((CombinatoricsGraphNs782.pow hG (CombinatoricsGraphNs782.core_arithmetic_eq_lem_90 hr) hk').mono (hG.up le_rfl (by omega)))
  have heq : (C.matrixDef_10 η).triv k t = t / matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236) ^ k * C.IsAbsLtPred36 η ^ k *
      (matrixLinearDef_196 X.F X.x (C.schemesCurvesDef_380 η) / matrixLinearDef_196 X.F X.x (C.artinGaloisDef_1550 s.σ.polynomial_rings_eq_lem_6236))⁻¹ ^ k := by
    obtain ⟨h1, h2⟩ := C.witt_subspace_ne_zero_lem_286 η
    have h0 := (C.schemes_curves_mem_lem_198 s.σ.polynomial_rings_eq_lem_6236).matrix_linear_ne_zero_lem_18.2.2
    have hq := right_ne_zero_of_mul_eq_one h2
    have hT := eq_inv_of_mul_eq_one_left h2
    simp only [Frame.artin_galois_eq_lem_9534, ArtinGaloisNs1470.matrixDef_10]
    rw [hT]
    field_simp
    ring
  rw [heq]
  exact artin_galois_prop_lem_78 hG h (i := 44) hw c

theorem ArtinGaloisNs30.triv (c : s.σ.Γ) (η : s.CoreArithmeticStruct60) {k : ℕ} (hk : k ≤ b) {t : X.K}
    (ht : X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) k b t) : C.IsArtinGaloisEqPred1774 J c (jump^[3] G b) ((C.matrixDef_10 η).triv k t) :=
  (artin_galois_prop_lem_2544 hG hs h c η (hG.core_arithmetic_le_lem_78 5 hk) (ht.mono (hG.core_arithmetic_le_lem_78 5 le_rfl))).mono
    (artin_galois_le_lem_3278 hG (k := 3) (by norm_num) (by norm_num) le_rfl)

theorem ArtinGaloisNs30.artin_galois_prop_lem_426 (c : s.σ.Γ) (η : s.CoreArithmeticStruct60) {f : CoreArithmeticStruct508 s.σ.g → X.K}
    (hf : ∀ a, X.MatrixLinearNs2534 J e (la s.σ.polynomial_rings_eq_lem_6236) a.1.1 b (f a)) (a : CoreArithmeticStruct444 s.σ.g) :
    C.IsArtinGaloisEqPred1774 J c (jump^[4] G b) (C.artin_galois_prop_lem_426 f η a) := by
  refine CombinatoricsGraphNs782.mono ?_ (artin_galois_le_lem_3278 hG (n := 55) (k := 4) (by norm_num) (by norm_num) le_rfl)
  rcases a with a | _ | _
  · exact artin_galois_prop_lem_2544 hG hs h c η (exp_le_lem_82 hG (i := 0) hs.model.genus a.1) ((hf a).mono (hG.core_arithmetic_le_lem_78 5 le_rfl))
  · exact (h.artinGaloisDef_428 c _).mono (hG.core_arithmetic_le_lem_78 55 le_rfl)
  · exact (abs_eq_lem_1162 hG hs h c η).mono (hG.up le_rfl (by omega))

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
