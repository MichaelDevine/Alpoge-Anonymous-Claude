module
public import Proofs.WittSubspace.CurveReductionWittSubspace332
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs230
public import Proofs.ArtinGalois.CurveReductionAbsStruct42
public import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFrames
import Proofs.AbelianHeights.CurveReductionIdealNormIdeal

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {d : ℕ}

structure ArtinGaloisNs2982 (s : ArtinGaloisNs502) (d : ℕ) (Ω : Type) : Type 1 where
  measurableDef_6 : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d
  X : Ω → SchemesCurvesNs262 s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (abelianHeightsDef_646 s.σ.g d) → (X o).K
  C : ∀ o, ArtinGaloisNs1470 measurableDef_6 (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).CoreArithmeticNs26 (J o) (e o)
  matrix_linear_mem_of_mvpoly_poly_lem_218 : ∀ i, (fun o => (C o).π.coeff i) ∈ PolynomialRingsNs822 (fun o => (X o).F) J
  core_arithmetic_mem_lem_138 : ∀ i, (fun o => (C o).a i) ∈ PolynomialRingsNs822 (fun o => (X o).F) J

abbrev ArtinGaloisNs2982.PolynomialRingsNs28 {Ω : Type} (V : ArtinGaloisNs2982 s d Ω) : Type := PolynomialRingsNs822 (fun o => (V.X o).F) V.J

abbrev ArtinGaloisNs2982.value_2 {Ω : Type} (V : ArtinGaloisNs2982 s d Ω) (o : Ω) : V.PolynomialRingsNs28 →+* (V.X o).F :=
  PolynomialRingsNs822.value_2 o

structure ArtinGaloisNs388 (hT : CoreArithmeticStruct80) (s : ArtinGaloisNs502) (d : ℕ) (Ω : Type) : Type 1 extends ArtinGaloisNs2982 s d Ω where
  f : ∀ o, CoreArithmeticStruct508 s.σ.g → (X o).K
  lam : Ω → CoreArithmeticStruct508 s.σ.g → ℝ
  IsLogPrimeEqPred : ℕ
  MatrixLinearNs2798 : ℝ
  reduced : ∀ o (k : CoreArithmeticNs88 s.σ.g), ArtinGaloisNs2306 ((X o).SchemesCurvesStruct118 k.1) (((C o).mvpolyPolyDef_368 hT).submodule_eq_lem_8 ((X o).SchemesCurvesStruct118 k.1) k.1)
    (((C o).mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) (IsLogPrimeEqPred * ((discr (X o).F).natAbs : ℝ) ^ IsLogPrimeEqPred) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, MatrixLinearNs230 X J e (measurableDef_6 s.σ.polynomial_rings_eq_lem_6236) i.1.1 fun o => f o i
  tendsto_eventually_lem_46 : ∀ o i, 0 < lam o i
  log_le_lem_366 : ∀ o i, |Real.log (lam o i)| ≤ MatrixLinearNs2798 * J o

theorem SchemesCurvesNs262.polynomial_rings_le_lem_1932 {g : ℕ} (X : SchemesCurvesNs262 g d) : 1 ≤ X.size :=
  abelian_heights_le_of_prime_spectrum_lem_32 _

theorem SchemesCurvesNs262.artin_galois_le_lem_2236 {g : ℕ} (X : SchemesCurvesNs262 g d) : Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 X.F ≤ X.size :=
  discr_log_le_of_prime_spectrum_lem _

theorem ArtinGaloisNs2982.matrix_linear_le_lem_14 {Ω : Type} (V : ArtinGaloisNs2982 s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).polynomial_rings_le_lem_1932.trans (V.size_le o)

theorem artin_galois_le_lem_1924 (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def PolynomialRingsNs822.artinGaloisDef_84 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    PolynomialRingsNs822 F H →+* PolynomialRingsNs822 (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), PolynomialRingsNs822.matrix_linear_mem_lem_18 φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ArtinGaloisNs702.matrix_linear_mem_lem_18 {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ ArtinGaloisNs702 F H x y) :
    (fun o => w (φ o)) ∈ ArtinGaloisNs702 (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := PolynomialRingsNs822.artinGaloisDef_84 (F := F) φ C hH
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (R : (PolynomialRingsNs822 F H)[X][Y]) o, IsCoreArithmeticEqPred2526 (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = IsCoreArithmeticEqPred2526 x y (φ o) R := fun R o => by
    simp only [core_arithmetic_eq_lem_15256, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h (φ o)⟩
theorem MatrixLinearNs230.tensorLiouvilleDef_10 {g : ℕ} {Ω Ω' : Type} {X : Ω → SchemesCurvesNs262 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (abelianHeightsDef_646 g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : MatrixLinearNs230 X J e la k t) (φ : Ω' → Ω) :
    MatrixLinearNs230 (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), ArtinGaloisNs702.matrix_linear_mem_lem_18 φ 1 (fun _ => artin_galois_le_lem_1924 _) h.bounded⟩

def ArtinGaloisNs2982.tensorLiouvilleDef_10 {Ω Ω' : Type} (V : ArtinGaloisNs2982 s d Ω) (φ : Ω' → Ω) : ArtinGaloisNs2982 s d Ω' where
  measurableDef_6 := V.measurableDef_6
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  matrix_linear_mem_of_mvpoly_poly_lem_218 i := PolynomialRingsNs822.matrix_linear_mem_lem_18 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => artin_galois_le_lem_1924 _) (V.matrix_linear_mem_of_mvpoly_poly_lem_218 i)
  core_arithmetic_mem_lem_138 i := PolynomialRingsNs822.matrix_linear_mem_lem_18 (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => artin_galois_le_lem_1924 _) (V.core_arithmetic_mem_lem_138 i)

def ArtinGaloisNs388.tensorLiouvilleDef_10 {hT : CoreArithmeticStruct80} {Ω Ω' : Type} (V : ArtinGaloisNs388 hT s d Ω) (φ : Ω' → Ω) :
    ArtinGaloisNs388 hT s d Ω' where
  toArtinGaloisNs2982 := V.toArtinGaloisNs2982.tensorLiouvilleDef_10 φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  IsLogPrimeEqPred := V.IsLogPrimeEqPred
  MatrixLinearNs2798 := V.MatrixLinearNs2798
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).tensorLiouvilleDef_10 φ
  tendsto_eventually_lem_46 o := V.tendsto_eventually_lem_46 (φ o)
  log_le_lem_366 o := V.log_le_lem_366 (φ o)

structure ArtinGaloisNs502.MatrixLinearNs220 (s : ArtinGaloisNs502) : Prop where
  abs_le_lem_2164 : s.β.ConvexMeasureConeNs24
  core_arithmetic_eq_lem_5888 : s.β.CoreArithmeticNs822
  injective : Function.Injective (Sum.elim (fun val_lt_lem_128 : s.σ.Γ × Fin 3 => s.σ.s val_lt_lem_128.1 val_lt_lem_128.2) s.basis)
  ne : ∀ l i, s.β.IsAbsPropPred48 l ≠ s.basis i

end Arithmetic2.CurveReduction
