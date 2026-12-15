module
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionWittSubspace706
public import Proofs.ArtinGalois.CurveReductionArtinGalois754
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) (J : ℝ)

abbrev IsArtinGaloisEqPred1774 (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := CombinatoricsGraphNs782 X.F J (C.artinGaloisDef_1550 c) (C.artinGaloisDef_428 c) n w

structure ArtinGaloisNs30 (n : ℕ) : Prop where
  mvpolyPolyDef_636 : ∀ c, (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (C.G c) ≤ n
  poly : (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.size C.π ≤ n
  value : ∀ a, (coreArithmeticDef_1356 X.F J).size (C.a a) ≤ n
  artinGaloisDef_1550 : ∀ c c', C.IsArtinGaloisEqPred1774 J c n (C.artinGaloisDef_1550 c')
  artinGaloisDef_428 : ∀ c c', C.IsArtinGaloisEqPred1774 J c n (C.artinGaloisDef_428 c')
  ratio : ∀ c c' j, C.IsArtinGaloisEqPred1774 J c n (C.artinGaloisDef_1590 c c' j)

variable {C J}

theorem ArtinGaloisNs30.mono {m n : ℕ} (h : C.ArtinGaloisNs30 J m) (hm : m ≤ n) : C.ArtinGaloisNs30 J n :=
  ⟨fun c => (h.mvpolyPolyDef_636 c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.artinGaloisDef_1550 c c').mono hm, fun c c' => (h.artinGaloisDef_428 c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end ArtinGaloisNs1470

theorem ArtinGaloisNs2982.CoreArithmeticNs3446.artin_galois_prop_lem_22 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ArtinGaloisNs502} {d b : ℕ} {Ω : Type}
    (hs : s.CoreArithmeticNs3446 b) (hd : d ≤ b) {V : ArtinGaloisNs2982 s d Ω} (hV : V.CoreArithmeticNs3446 b) (o : Ω) :
    (V.C o).ArtinGaloisNs30 (V.J o) (jump^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.core_arithmetic_le_lem_78 5 hs.model.genus
  have hdb : d ≤ G^[5] b := hG.core_arithmetic_le_lem_78 5 hd
  have hcb : wittSubspaceDef_332 s.σ.g ≤ G^[5] b := core_arithmetic_le_lem_6068 hG (i := 0) (hG.core_arithmetic_le_lem_78 0 hs.model.genus)
  have he := V.artin_galois_exists_lem_12 o
  have matrix_eq_zero_lem_168 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ jump^[5] G b := fun n hn hx =>
    hG.core_arithmetic_le_lem_5392 (k := 1) (hG.core_arithmetic_le_lem_386 hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ jump^[5] G b := fun hx => hG.computable_le_lem_6 5 hx
  have hE := fun c => (V.C o).schemes_curves_mem_lem_198 c
  refine ⟨fun c => matrix_eq_zero_lem_168 (5 + 30) (by norm_num) (SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_prop_lem_1938 hG hg hgb hdb hcb he (hE c) hcb (V.measurableDef_6 c')).mono
      (matrix_eq_zero_lem_168 (5 + 74) (by norm_num) le_rfl)
  · exact (SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_prop_lem_406 hG hg hgb hdb hcb he (hE c) hcb (V.measurableDef_6 c')).mono
      (matrix_eq_zero_lem_168 (5 + 74) (by norm_num) le_rfl)
  · exact (SchemesCurvesNs262.PolynomialRingsNs2092.matrix_linear_prop_lem_1056 hG hg hgb hdb hcb he (hE c) hcb (V.measurableDef_6 c' j)
      (V.measurableDef_6 c 0)).mono (matrix_eq_zero_lem_168 (5 + 74) (by norm_num) le_rfl)

end Arithmetic2.CurveReduction
